import io
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from terminology_json_stream import CatalogueStream


class CatalogueStreamingTests(unittest.TestCase):
    def test_every_chunk_boundary_preserves_full_fields(self):
        data = {"commit": "a" * 40, "entries": [
            {"id": "X", "text": "𠀀引号：\"]é", "value": 1.24e-21},
            {"id": "Y", "model": {"nested": [None, 1002355623, {"x": -12.5}, False]}},
        ], "modules": ["CnLaw"], "dirty": False, "proofs": [], "count": 1234567890123}
        encoded = json.dumps(data, ensure_ascii=False, indent=2)
        for chunk in range(1, 30):
            out = {}
            for event in CatalogueStream(io.StringIO(encoded), chunk_size=chunk):
                if event.is_array_header:
                    out[event.key] = []
                elif event.ordinal is None:
                    out[event.key] = event.value
                else:
                    out[event.key].append(event.value)
            self.assertEqual(out, data)

    def test_bad_input_never_yields_a_complete_catalogue(self):
        for sample in ('{"x":[],"x":[]}', '{"entries":[1,]}', '{"entries":[]}junk',
                       '{"entries":[1.]}', '{"entries":[01]}'):
            with self.assertRaises(ValueError):
                list(CatalogueStream(io.StringIO(sample), chunk_size=2))
