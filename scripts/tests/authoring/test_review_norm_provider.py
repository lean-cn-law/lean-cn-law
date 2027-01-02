"""Qualification of actual registered Norm provider metadata, not a law whitelist."""
from pathlib import Path
import sys, unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from review_norm_provider import select_provider
from review_registry_plan import RegistryPlan, render_driver

class ReviewNormProviderTests(unittest.TestCase):
    root=Path(__file__).resolve().parents[3]
    def test_registered_edition_is_not_effective_date(self):
        p=select_provider(self.root,"cn_03_001","2020-05-28")
        self.assertIsNotNone(p)
        self.assertEqual(p.effective,"2021-01-01")
        self.assertIsNone(select_provider(self.root,"cn_03_001","2021-01-01"))
        self.assertIsNone(select_provider(self.root,"cn_01_001","2004-03-14"))
        self.assertIsNone(select_provider(self.root,"unregistered","2020-05-28"))
    def test_only_actual_two_national_modules(self):
        p=select_provider(self.root,"cn_07_007","2016-07-02")
        self.assertEqual(len(p.modules()),2)
        plan=RegistryPlan("cn_07_007","2016-07-02",20160702,"day",
            "Fixture.Archive","Fixture.Family.editionFamily","Fixture.Edition",
            (("Fixture.Author","Fixture.Author.article"),))
        driver=render_driver(plan,p)
        self.assertEqual(len([line for line in driver.splitlines() if line.startswith("import CnLawNational.")]),2)
        self.assertIn(p.sha256,driver);self.assertIn(p.edition,driver)
        self.assertNotIn("import CnLawNational\n",driver)
        with self.assertRaises(ValueError):render_driver(plan,select_provider(self.root,"cn_01_001","2018-03-11"))
if __name__=="__main__":unittest.main()
