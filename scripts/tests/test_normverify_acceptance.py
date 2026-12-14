import pathlib
import sys
import unittest
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
from verification.check_normverify_acceptance import acceptance_errors


class AcceptanceTest(unittest.TestCase):
    def report(self, **changes):
        row = dict(law="fixture",edition="v1",article=1,suffix=0,status="complete",currentSnapshot=True)
        return dict(schema=1,selection="discovered",articles=[dict(row,**changes)])

    def test_complete_selected_scope_and_unrelated_statute(self):
        self.assertEqual(acceptance_errors(self.report(),"fixture","v1",1,1),[])
        self.assertTrue(acceptance_errors(self.report(),"other","v1",1,1))

    def test_partial_missing_wrong_edition_and_deferral_block(self):
        for report,edition,last in [
            (self.report(status="partial"),"v1",1),
            (self.report(),"v1",2),
            (self.report(),"v2",1),
            (self.report(currentSnapshot=False),"v1",1),
            (self.report(approvedDeferrals=[{"review":"fixture"}]),"v1",1),
        ]:
            self.assertTrue(acceptance_errors(report,"fixture",edition,1,last))
        r=self.report();r["articles"]*=2
        self.assertTrue(acceptance_errors(r,"fixture","v1",1,1))

    def test_incremental_or_invalid_report_is_not_full_acceptance(self):
        r=self.report();r["selection"]="incremental"
        with self.assertRaises(ValueError): acceptance_errors(r,"fixture","v1",1,1)
        with self.assertRaises(ValueError): acceptance_errors(self.report(),"fixture","v1",0,1)


if __name__ == "__main__":
    unittest.main()
