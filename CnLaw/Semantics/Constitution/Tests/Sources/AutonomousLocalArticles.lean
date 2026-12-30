-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«109-LocalAudit»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«110-LocalGovernmentAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«111-GrassrootsAutonomy»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«113-AutonomousRepresentation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«114-AutonomousExecutiveOffices»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«115-AutonomousPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«116-AutonomousLegislation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«117-AutonomousFinance»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«118-AutonomousEconomy»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«119-AutonomousCulture»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«120-AutonomousPublicSecurity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«121-AutonomousLanguageUse»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«122-AutonomousSupport»

open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

#guard (checkedSites [article109] article109).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article110] article110).any fun rows => rows.length == 24 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article111] article111).any fun rows => rows.length == 24 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article113] article113).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article114] article114).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article115] article115).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article116] article116).any fun rows => rows.length == 18 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article117] article117).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article118] article118).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article119] article119).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article120] article120).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article121] article121).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

#guard (checkedSites [article122] article122).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
