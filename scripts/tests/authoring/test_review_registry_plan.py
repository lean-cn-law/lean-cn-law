"""Nonlegal metadata fixture: no model or source quotation is invented."""
from pathlib import Path
import sys
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from review_registry_plan import plan_registries, render_driver

def provider(module,law,*keys):
    return {"kind":"provider","module":module,"references":[{"law":law,"edition":k} for k in keys]}

def author(module,decl,law,family,edition_days,positions):
    return dict(kind="author",module=module,declaration=decl,law=law,family=family,
                familyModule=family.rsplit(".",1)[0],basis="test-calendar",
                editions=[dict(reference=dict(law=law,edition=k),effectiveDay=d) for k,d in edition_days],
                positions=[dict(edition=k,article=a,paragraph=p) for k,a,p in positions])

class ReviewRegistryPlanTests(unittest.TestCase):
    def fixture(self):
        old=provider("Fixture.ArchiveA","fixtureA","old","current")
        a=author("Fixture.A","Fixture.A.article","fixtureA","Fixture.FamilyA.editionFamily",
                 [("old",20200101),("current",20240101)],[])
        b=author("Fixture.B","Fixture.B.article","fixtureB","Fixture.FamilyB.editionFamily",
                 [("registered",20230101)],[("registered","1","1")])
        c=author("Fixture.C","Fixture.C.article","fixtureB","Fixture.FamilyB.editionFamily",
                 [("registered",20230101)],[("registered","2","1")])
        new=provider("Fixture.ArchiveB","fixtureB","registered")
        return [old,a,b,c], ["Fixture.A","Fixture.B","Fixture.C"], ["Fixture.ArchiveA"], [new], ["Fixture.ArchiveB"]

    def test_actual_roster_shape_and_packet_reservation(self):
        plans, unavailable=plan_registries(*self.fixture(),as_of_day=20260101,packet_reserved={"fixtureA"})
        self.assertEqual(len(plans),1)
        p=plans[0]
        self.assertEqual((p.law,p.edition,p.provider),("fixtureB","registered","Fixture.ArchiveB"))
        driver=render_driver(p)
        self.assertIn("Fixture.FamilyB.editionFamily.reference?",driver)
        self.assertIn("Fixture.FamilyB.articlePreparedWindows.windowIndex", driver)
        self.assertIn("Fixture.B.article,",driver)
        self.assertIn("Fixture.C.article",driver)
        self.assertNotIn("Fixture.A.article",driver)
        self.assertIn("fixtureA",unavailable)
        self.assertEqual(p.active_positions,(("1","1"),("2","1")))
        self.assertEqual(len(p.digest()),64)
        # An independently supplied archive is not an active author roster.
        plans,unavailable=plan_registries(*self.fixture(),as_of_day=0,packet_reserved=set(),selected={"fixtureA":"current"})
        self.assertEqual(plans,[])
        self.assertIn("active authored source positions",unavailable["fixtureA"])

    def test_provider_and_edition_guards(self):
        rows,authors,old,new,newmods=self.fixture()
        for bad in ([provider("Fixture.ArchiveB","fixtureB","wrong")],
                    [provider("Fixture.ArchiveB","fixtureA","current")],[]):
            with self.assertRaises(ValueError):
                plan_registries(rows,authors,old,bad,newmods,as_of_day=20260101,packet_reserved=set())
        with self.assertRaises(ValueError):
            plan_registries(rows,authors,old,new,newmods,as_of_day=20260101,
                            packet_reserved=set(),selected={"fixtureB":"not-registered"})
        plans,unavailable=plan_registries(rows,authors,old,new,newmods,as_of_day=20190101,packet_reserved=set())
        self.assertEqual(plans,[])
        self.assertEqual(set(unavailable),{"fixtureA","fixtureB"})

if __name__ == "__main__":
    unittest.main()
