# Law reading and selected sentence review

The static `law-review.html` page reads the same independently registered legal
archives as verification. Its catalogue is discovered from the repository's
registered complete-text snapshots, rather than a fixed list of statutes. One
source edition is written at a time. Article, paragraph and sentence coordinates come from
the official archive, not from splitting authored text. The timeline lists
registered editions and their separate effective date/precision. At most seven
nearby edition markers are rendered; the browser fetches the selected edition
and, when present, only the requested sentence's review JSON. Original printed
blocks for which the canonical parser cannot establish exact sentence boundaries
remain visible as unsegmented source, without invented sentence numbers. The
article navigational roster is searchable; only a small law result page is rendered.

## Current-edition publication

Ordinary Pages builds never invoke Lean, discover arbitrary local packets or
approve a source signature. In the absence of a matching approved artifact they
publish the independent text with explicit zero current review coverage.

1. On the reviewed clean checkout, run the existing
   `python3 scripts/verify_static_batch.py` (without `--verify`). Inspect the
   printed source digest. This is the existing approval boundary.
2. In the existing official CI workflow, dispatch that exact reviewed commit
   with `review_packet_source` equal to the externally reviewed 64-hex digest.
   The optional step reuses the existing Core compilation and terminology
   catalogue, runs the original approved static-vs-formal packet gate, and
   selects one independently registered current edition. One native process
   reads the packet once and streams the actual registered source roster
   through the same sentence review function used by the single-source reader.
3. Only a successful official main manual CI run at exactly the Pages checkout
   HEAD can supply the named `law-review-current` artifact. It contains a
   manifest and a canonical workbench JSON, not executable code. Pages checks
   the exact HEAD, source signature, independent archive signature, packet
   digest recorded by verification, workbench digest, edition roster and every
   independent source quotation/address before producing sentence shards.
   A mismatch fails closed. The existing cross-review route stays available.

For a trusted existing packet with externally approved source and artifact
digests, the same producer can avoid rebuilding the packet:

```sh
python3 scripts/review_site_bundle.py /tmp/law-review-current \
  --approved-source "$APPROVED_SOURCE" \
  --approved-artifact "$APPROVED_ARTIFACT" \
  --terminology "$EXACT_HEAD_TERMINOLOGY_JSON"
python3 scripts/build_site.py --check-links --output-dir /tmp/law-review-site \
  --law-review-bundle /tmp/law-review-current
```

The source digest must match the reviewed checkout, the packet must exist in
the original verified store, and the artifact digest must not be taken from an
untrusted receipt. If no externally approved existing artifact is supplied,
the original strict verification gate runs once. No all-edition semantic
precomputation is part of this workflow.

For a specific historical registered edition the existing
`export_selected_review.py --all-provisions --edition <registered-key>`
exports only that edition, using the same approved packet/index. It is not
silently treated as current or packaged by the current-edition Pages consumer.

## Coverage

The existing packet adapter remains limited to its own registered historical
instrument. An independent native registry selection can be requested with
two explicit manual CI inputs: the reviewed full source commit in
`review_native_commit` and an exact JSON law-to-registered-edition mapping in
`review_native_editions`. This is not an approval of a static packet and
cannot substitute for the existing packet adapter, even when its packet is absent.

The existing Core independent corpus check writes its actual author/family and
compiled archive-provider inventory once. Native selection uses that inventory
to generate only the explicit selected edition drivers using the common native
review reader. No second author scan, law-specific switch or automatic
all-law/all-edition work is added. The resulting native workbench has its own
reviewed commit, inventory, source plan and emitted-row digest. The single
same-HEAD site artifact may carry a verified packet, native registry inputs, or
both; Pages validates each custody separately. Coverage outside the selected
modeled source rows remains independent raw text. This is not a finding about
a statute's present applicability.
