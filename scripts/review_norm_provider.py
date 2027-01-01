"""Select the existing independently registered Norm provider for an explicit source edition."""
from __future__ import annotations
from dataclasses import dataclass, asdict
import json
from pathlib import Path
from lean_module_path import valid_module_name
from verification import norm_verify_generation as registry

@dataclass(frozen=True)
class NormProvider:
    law: str
    edition: str
    effective: str
    sha256: str
    statute: str
    items: str
    fingerprint: str

    def modules(self):
        return tuple(dict.fromkeys(n.rsplit(".",1)[0] for n in (self.statute,self.items,self.fingerprint)))

    def expression(self):
        j=lambda x:json.dumps(x,ensure_ascii=False)
        return ("CnLawNormVerify.ReviewNormSelection.provider "
                +f"{{ law := {j(self.law)}, edition := {j(self.edition)}, items := {self.items} }} "
                +f"{self.statute} {j(self.effective)} {self.fingerprint} {j(self.sha256)}")

def select_provider(root:Path,law:str,edition:str):
    # Existing registration validation is rooted in its actual checkout.
    if root.resolve()!=registry.ROOT.resolve():
        raise ValueError("Norm registration checkout differs from requested root")
    sources=registry.registered_sources(registry.load_registrations(root=root))
    matches=[s for s in sources.values() if (s["law"],s["edition"])==(law,edition)]
    if not matches:return None
    if len(matches)!=1:raise ValueError("ambiguous registered Norm source")
    selected=matches[0]
    p=NormProvider(**{k:selected[k] for k in NormProvider.__dataclass_fields__})
    if not all(valid_module_name(n) for n in (p.statute,p.items,p.fingerprint)):
        raise ValueError("invalid Norm declaration name")
    if any(any(ord(c)<32 for c in v) for v in (p.law,p.edition,p.effective,p.sha256)):
        raise ValueError("unsafe Norm registration")
    return p

def descriptor(provider):
    return asdict(provider) if provider is not None else None

def registered_descriptor(root,law,edition,claimed):
    """Validate only explicitly supplied provider records against the source registry."""
    if claimed is None:return None
    actual=select_provider(root,law,edition)
    if actual is None or descriptor(actual)!=claimed:
        raise ValueError("Norm provider is not the exact selected registration")
    return actual

def render_packet_driver(provider):
    # The existing packet adapter alone owns its historical-law reader.
    imports=["CnLawNormVerify.ReviewPacketSelection","CnLawNormVerify.ReviewNormSelection",*provider.modules()]
    j=lambda x:json.dumps(x,ensure_ascii=False)
    return ("".join(f"import {m}\n" for m in imports)
            +"\nopen CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution in\n"
             "def main (args : List String) : IO Unit := do\n"
             '  let [file,count,edition,provision] := args | throw (IO.userError "expected packet owner-count edition provision")\n'
             '  let some owners := count.toNat? | throw (IO.userError "invalid owner count")\n'
             f'  unless edition == {j(provider.edition)} do throw (IO.userError "wrong selected Norm edition")\n'
             "  let articles ← CnLawNormVerify.ReviewPacketSelection.read file owners\n"
             f"  let normProvider ← {provider.expression()}\n"
             "  let archive := CnLaw.Generated.Corpus.Constitution.archive\n"
             "  CnLawNormVerify.ReviewNormSelection.emit archive articlePreparedWindows.referenceFor?\n"
             "    (articlePreparedWindows.windowIndex archive.editions) articles edition\n"
             '    (if provision == "--all-provisions" then none else some provision) normProvider\n')
