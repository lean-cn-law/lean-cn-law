"""Synthetic inputs only. No digest here is presented as compiler output."""
from copy import deepcopy
from pathlib import Path
import build_review as review
import review_impact as impact
import review_proof_version as proof


def source(registration="registered", edition="2026-03-17", article=1):
    return dict(registration=registration, law="fixture-only", title="Synthetic test source", edition=edition,
                article=article, suffix=0, paragraph="1", quotation="Fixture text")


def binding(name="Example.binding"):
    support = source(edition="2020-12-25", article=2)
    return dict(module="CnLaw.Fixture", declaration=name, kind="value", **source(), reading="declared",
                models=["Example.helper"], modelTypes=["Nat"], supporting=[support],
                readingDetail=dict(methods=["literal"], conclusion="Fixture conclusion", scopeNote="Fixture scope",
                                   assumptions=[], externalFacts=[],
                                   supports=[dict(source=deepcopy(support), role="historicalText", scopeNote="Background only")]))


def fixture():
    row = dict(id="main", edition="edition", dep="Test", title="Public fixture", headline="Question",
               summary="Unchanged material", proof="CnLaw/Fixture.lean", aliases=[], other=[],
               theorems=["Example.main", "Example.support"],
               evidence=dict(files=["CnLaw/Fixture.lean"], sources=[["scan", "main"]],
                             theorems=["Example.main", "Example.support"]))
    row["key"] = review.question_key(row)
    data = dict(groups=[[row], [], [], []], edition="edition", pilot=[row], date="test", repo=review.REPO)
    snapshot = impact.snapshot(data, "fixture-head")
    snapshot["declarations"] = {
        "Example.main": dict(type="a" * 64, value=None, deps=["Example.helper", "Example.binding"]),
        "Example.support": dict(type="b" * 64, value=None, deps=["Example.binding"]),
        "Example.helper": dict(type="a" * 64, value="c" * 64, deps=[]),
        "Example.binding": dict(type="a" * 64, value="f" * 64, deps=[]),
    }
    return data, snapshot, [binding()]


class SyntheticIndex:
    """A test-only stand-in for an available binding provider, never a codec."""
    def describe(self, roots, graph):
        return {"fixture": "independent of graph"}, []


def trusted_fixture(snapshot):
    return proof.Evidence(snapshot, SyntheticIndex(), gaps=(), root=Path(__file__).resolve().parents[2] / "tests/fixtures/review-proof",
                          origins={name:"CnLaw/Fixture.lean" for name in ("Example.main", "Example.support")})


def browser_fixture():
    data, before, _ = fixture()
    after = deepcopy(before)
    after["declarations"]["Example.helper"]["value"] = "d" * 64
    result = {}
    for label, snapshot in (("before", before), ("after", after), ("unknown", dict(before, declarations=None))):
        page = proof.attach(data, trusted_fixture(snapshot))
        page.update(practice=True, pilot=["main"], revision="fixture", reviewCenter="defects/index.html")
        result[label] = page
    return result
