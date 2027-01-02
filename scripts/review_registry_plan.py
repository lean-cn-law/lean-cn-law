"""Plan native review exports from existing actual compiled corpus discovery."""
from __future__ import annotations
from dataclasses import asdict, dataclass
import json
from lean_module_path import valid_module_name
from verification.generate_national_corpus_shards import discover_catalog, provider_references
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
    # One occurrence per actual authored source row, including repeated paragraphs.
    active_positions: tuple[tuple[str,str], ...] = ()

    def digest(self) -> str:
        return signature(asdict(self))


def plan_registries(author_records, author_modules, independent_modules,
                    generated_provider_records, generated_modules, *,
                    as_of_day: int, packet_reserved: set[str], selected=None):
    """Reuse the original gated corpus discovery, then actual generated providers.

    packet_reserved is the actual instrument roster from the existing packet
    adapter(s), including laws with no current approved packet. These laws
    cannot be silently substituted by a native-registry publication.
    """
    families, old = discover_catalog(author_records, author_modules, independent_modules)
    new = provider_references(generated_provider_records, generated_modules, provider_only=True)
    expected = {(law,key) for law,row in families.items() if not row["covered"]
                for key,_ in row["identity"][2]}
    if set(new) != expected or old.keys() & new.keys():
        raise ValueError("generated provider references disagree with verified corpus requirements")
    providers = {**old, **new}
    if selected is not None and not set(selected) <= families.keys():
        raise ValueError("requested law has no actual compiled author family")
    plans, unavailable = [], {}
    for law, f in sorted(families.items()):
        if selected is not None and law not in selected:
            continue
        if law in packet_reserved:
            unavailable[law] = "reserved for its approved packet adapter"
            continue
        family,family_module,edition_rows,basis = f["identity"]
        editions = dict(edition_rows)
        explicit = None if selected is None else selected[law]
        if explicit is not None:
            if explicit not in editions:
                raise ValueError("requested edition has no actual registered family")
            key = explicit
        else:
            eligible = [(day,key) for key,day in editions.items() if day <= as_of_day]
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
        positions = [(p["article"],p["paragraph"])
            for row in author_records if row["kind"]=="author" and row["law"]==law
            for p in row["positions"] if p["edition"]==key]
        if any(not all(isinstance(v,str) and v for v in position) for position in positions):
            raise ValueError("invalid active authored source position")
        if not positions:
            unavailable[law] = "registered edition lacks actual active authored source positions"
            continue
        plans.append(RegistryPlan(law,key,editions[key],basis,provider,
                                  family,family_module,tuple(sorted(f["authors"])),tuple(sorted(positions))))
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
