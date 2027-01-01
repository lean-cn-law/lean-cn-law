"""A nonlegal metadata fixture exercises independent native and packet custody."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))

import native_review_bundle as native
import review_site_bundle as site
from review_registry_plan import plan_registries


class NativeReviewBundleTests(unittest.TestCase):
    def fixture(self,root):
        head="a"*40;law="fixtureNative";edition="registered"
        module="Fixture.Author";family="Fixture.Edition.family"
        provider="CnLaw.Generated.Corpus.National.fixtureNative"
        generated=root/"CnLaw/Generated/Corpus/National/fixtureNative.lean"
        generated.parent.mkdir(parents=True);generated.write_text("-- nonlegal test fixture\n")
        record=dict(kind="author",module=module,declaration="Fixture.Author.article",law=law,
            family=family,familyModule="Fixture.Edition",basis="test",
            editions=[dict(reference=dict(law=law,edition=edition),effectiveDay=20200101)],
            positions=[dict(edition=edition,article="1",paragraph="1")])
        provider_row=dict(kind="provider",module=provider,references=[dict(law=law,edition=edition)])
        inventory=dict(schema=1,commit=head,authors=[module],independentProviders=[],records=[record],
                       generatedProviders=[provider],generatedRecords=[provider_row])
        d=root/"bundle";d.mkdir()
        f=d/native.INVENTORY;f.write_text(json.dumps(inventory),"utf8")
        inv_sha=native.sha(f)
        selection={law:edition}
        plans,_=plan_registries([record],[module],[],[provider_row],[provider],as_of_day=0,
                               packet_reserved={"fixturePacket"},selected=selection)
        plan=plans[0];emission="c"*64
        row=dict(source=dict(law=law,edition=edition,identity="fixture-owner",registration="registered",
                            position=dict(articleKey="1",path=[1,1])),grammarReview=dict(schema=2))
        workbench=dict(sourceRef=head,groups=[dict(syntaxRows=[row])],nativeSelection=dict(
            kind="registered-native-registry",law=law,edition=edition,inventory=inv_sha,
            plan=plan.digest(),emission=emission))
        path=d/"native-0.json";path.write_text(json.dumps(workbench),"utf8")
        entry=dict(law=law,edition=edition,plan=plan.digest(),emission=emission,file=path.name,
                   rows=1,workbench=native.sha(path))
        manifest=dict(schema=2,commit=head,packet=None,native=dict(reviewedCommit=head,selection=selection,
                      inventory=inv_sha,entries=[entry]))
        (d/site.MANIFEST).write_text(json.dumps(manifest),"utf8")
        return head,module,d,path,workbench,manifest

    def test_explicit_selection(self):
        self.assertEqual(native.parse_selection('{"fixture":"registered"}'),{"fixture":"registered"})
        for raw in ('{}','[]','{"fixture":""}','{"fixture":"a","fixture":"b"}','{"fixture":null}'):
            with self.assertRaises(ValueError):native.parse_selection(raw)

    def test_native_custody_does_not_inherit_packet_approval(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);head,module,d,path,w,m=self.fixture(root)
            with patch.object(site,"revision",return_value=head), \
                 patch.object(site,"current_instrument",return_value="fixturePacket"), \
                 patch.object(native,"import_catalog",return_value=([module],[])):
                self.assertEqual(site.validate_bundle(root,d),(path,))
                receipt=d/site.MANIFEST
                for field,value in (("reviewedCommit","e"*40),("inventory","e"*64),
                                    ("selection",{"fixtureNative":"unknown"})):
                    receipt.write_text(json.dumps({**m,"native":{**m["native"],field:value}}),"utf8")
                    with self.assertRaises(ValueError):site.validate_bundle(root,d)
                receipt.write_text(json.dumps(m),"utf8")
                with patch.object(site,"current_instrument",return_value="fixtureNative"):
                    with self.assertRaises(ValueError):site.validate_bundle(root,d)
                # Even the correct same-head native workbench must not pass
                # a packet receipt or an arbitrary extra custody field.
                forged={**w,"staticSelection":{"source":"b"*64,"artifact":"d"*64}}
                path.write_text(json.dumps(forged),"utf8")
                entry={**m["native"]["entries"][0],"workbench":native.sha(path)}
                receipt.write_text(json.dumps({**m,"native":{**m["native"],"entries":[entry]}}),"utf8")
                with self.assertRaises(ValueError):site.validate_bundle(root,d)
                path.write_text(json.dumps(w),"utf8");receipt.write_text(json.dumps(m),"utf8")
                (d/"extra.json").write_text("{}")
                with self.assertRaises(ValueError):site.validate_bundle(root,d)

    def test_combined_manifest_keeps_two_validation_boundaries(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);head,module,d,path,w,m=self.fixture(root)
            packet_path=d/site.WORKBENCH;packet_path.write_text("{}","utf8")
            packet={"testPacketReceipt":"separate-boundary"}
            (d/site.MANIFEST).write_text(json.dumps({**m,"packet":packet}),"utf8")
            with patch.object(site,"revision",return_value=head), \
                 patch.object(site,"current_instrument",return_value="fixturePacket"), \
                 patch.object(native,"import_catalog",return_value=([module],[])), \
                 patch.object(site,"validate_packet",return_value=packet_path) as packet_gate:
                self.assertEqual(site.validate_bundle(root,d),(packet_path,path))
                packet_gate.assert_called_once_with(root,d,packet)
                # An otherwise accepted packet cannot authorize wrong native custody.
                (d/site.MANIFEST).write_text(json.dumps({**m,"packet":packet,
                    "native":{**m["native"],"reviewedCommit":"e"*40}}),"utf8")
                with self.assertRaises(ValueError):site.validate_bundle(root,d)


if __name__=="__main__":unittest.main()
