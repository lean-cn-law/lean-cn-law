"""Plan native review exports from existing actual compiled corpus discovery."""
from __future__ import annotations
from dataclasses import asdict, dataclass
import json
from lean_module_path import valid_module_name
from verification.generate_national_corpus_shards import discover_requirements, _reference
from verify_static_batch import signature


@dataclass(frozen=True)
class RegistryPlan:
    law: str
    edition: str
    effective_day: int
    basis: str
    provider: str
    family: str
    family_module: str
    authors: tuple[tuple[str,str], ...]

    def digest(self) -> str:
        return signature(asdict(self))


def provider_references(records, expected_modules, *, provider_only=False):
    """Unique actual independent provider per registered reference."""
    by_module = {}
    for row in records:
        if row["kind"] != "provider":
            if provider_only:
                raise ValueError("foreign row in generated-provider discovery")
            continue
        module = row["module"]
        refs = [_reference(r) for r in row["references"]]
        if module not in expected_modules or not refs or len(set(refs)) != len(refs):
            raise ValueError("unexpected or ambiguous independent provider")
        refs = frozenset(refs)
        if module in by_module and by_module[module] != refs:
            raise ValueError("conflicting repeated provider metadata")
        by_module[module] = refs
    if set(by_module) != set(expected_modules):
        raise ValueError("missing actual independent provider")
    owners = {}
    for module, refs in by_module.items():
        for ref in refs:
            if ref in owners:
                raise ValueError("overlapping provider reference")
            owners[ref] = module
    return owners


def plan_registries(author_records, author_modules, independent_modules,
                    generated_provider_records, generated_modules, *,
                    as_of_day: int, packet_reserved: set[str], selected=None):
    """Reuse the original gated corpus discovery, then actual generated providers.

    packet_reserved is the actual instrument roster from the existing packet
    adapter(s), including laws with no current approved packet. These laws
    cannot be silently substituted by a native-registry publication.
    """
    requirements = discover_requirements(author_records, author_modules, independent_modules)
    old = provider_references(author_records, independent_modules)
    new = provider_references(generated_provider_records, generated_modules, provider_only=True)
    expected = {(law,key) for law,r in requirements.items() for key,_ in r["identity"][2]}
    if set(new) != expected or old.keys() & new.keys():
        raise ValueError("generated provider references disagree with verified corpus requirements")
    providers = {**old, **new}
    families = {}
    for row in author_records:
        if row["kind"] != "author":
            continue
        law = row["law"]
        decl, module = row["declaration"], row["module"]
        if not valid_module_name(decl) or not valid_module_name(module):
            raise ValueError("unsafe actual author name in discovery")
        entry = families.setdefault(law, {"family": row["family"], "family_module": row["familyModule"],
             "basis": row["basis"], "editions": {r["reference"]["edition"]:r["effectiveDay"] for r in row["editions"]},
             "authors": []})
        entry["authors"].append((module,decl))
    if selected is not None and not set(selected) <= families.keys():
        raise ValueError("requested law has no actual compiled author family")
    plans, unavailable = [], {}
    for law, f in sorted(families.items()):
        if selected is not None and law not in selected:
            continue
        if law in packet_reserved:
            unavailable[law] = "reserved for its approved packet adapter"
            continue
        explicit = None if selected is None else selected[law]
        if explicit is not None:
            if explicit not in f["editions"]:
                raise ValueError("requested edition has no actual registered family")
            key = explicit
        else:
            eligible = [(day,key) for key,day in f["editions"].items() if day <= as_of_day]
            if not eligible:
                unavailable[law] = "no registered effective edition on requested day"
                continue
            latest = max(day for day,_ in eligible)
            candidates = [key for day,key in eligible if day == latest]
            if len(candidates) != 1:
                unavailable[law] = "ambiguous effective-day roster; explicit edition required"
                continue
            key = candidates[0]
        provider = providers.get((law,key))
        if provider is None:
            unavailable[law] = "registered edition lacks an independent archive"
            continue
        plans.append(RegistryPlan(law,key,f["editions"][key],f["basis"],provider,
                                  f["family"],f["family_module"],tuple(sorted(f["authors"]))))
    return plans, unavailable


def render_driver(plan: RegistryPlan, norm_provider=None) -> str:
    """Generate imports and actual compiled declaration selection only."""
    names = [plan.provider, plan.family, plan.family_module] + [n for a in plan.authors for n in a]
    if not all(valid_module_name(n) for n in names) or not plan.authors:
        raise ValueError("unsafe or empty reviewed registry driver")
    if not isinstance(plan.edition,str) or not plan.edition or any(ord(c)<32 for c in plan.edition):
        raise ValueError("invalid registered edition key")
    prepared = plan.family.rsplit(".",1)
    if len(prepared)!=2 or prepared[1]!="editionFamily":
        raise ValueError("missing standard edition-family declaration")
    prepared=prepared[0]+".articlePreparedWindows"
    if norm_provider is not None and (norm_provider.law,norm_provider.edition)!=(plan.law,plan.edition):
        raise ValueError("Norm provider selects a different registered law/edition")
    reader = "CnLawNormVerify.ReviewCompetitionSelection" if norm_provider is None else "CnLawNormVerify.ReviewNormSelection"
    imports = dict.fromkeys([reader, plan.provider,
                             plan.family_module, *(m for m,_ in plan.authors),
                             *(() if norm_provider is None else norm_provider.modules())])
    declarations = ",\n     ".join(d for _,d in plan.authors)
    return ("".join(f"import {m}\n" for m in imports)
            + "\ndef main : IO Unit := do\n"
            + ("" if norm_provider is None else f"  let normProvider ← {norm_provider.expression()}\n")
            + f"  {reader}.emit {plan.provider}.archive\n"
              f"    {plan.family}.reference?\n"
              f"    ({prepared}.windowIndex {plan.provider}.archive.editions)\n"
              f"    [{declarations}] {json.dumps(plan.edition,ensure_ascii=False)} none"
              + ("\n" if norm_provider is None else " normProvider\n"))
