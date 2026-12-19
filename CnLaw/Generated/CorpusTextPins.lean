-- AI: Generated from corpus/manifest.json.
namespace CnLaw.CorpusTextPins

def pins : List (String × String) := [
  ("constitution-history/amendment-1979.txt", "9e7cf3dab2a423b129e940c4975ec579178544a775cae9a89fdd582f3c3d21c5"),
  ("constitution-history/amendment-1980.txt", "9c42cbf1a05bb95b085f66e4e240120069a96a00d1c2b2bbcb8a219d7986d844"),
  ("constitution-history/amendment-1988.txt", "2784af6f83419d5ee8c0256b7db2c190c98d181301885e39b9792da8aeb64343"),
  ("constitution-history/amendment-1993.txt", "071245f6fce7a7bdca105a3e9799b669d9558c934fd30043381d50952f0ca18e"),
  ("constitution-history/amendment-1999.txt", "f9c2d3208bbeee13ea5da97d96c7c48ee0d078a8da176a41356ac1e5e5cec427"),
  ("constitution-history/amendment-2004.txt", "684890b13760696d39cb60e01f7cbe9e431876e1567204738aafceefad69b91d"),
  ("constitution-history/amendment-2018.txt", "c2e20577c776dd7a01d2805e227103fe176d25cdef712239568fb725e8350843"),
  ("constitution-history/edition-1954.txt", "45f86dad31082c00c12cac0cfac7415bd3ac2d09e074a7df8088fbb172aac35f"),
  ("constitution-history/edition-1975.txt", "cc0c5bedb00ba1919b32f8db82db0eca81e5cf99f223c5e8742d1abb1d0715b7"),
  ("constitution-history/edition-1978.txt", "a1d1a87e5eb7bc035324d9aa9939a4e3f6a58bb3f0eee127a7f8d778f0001072"),
  ("constitution-history/edition-1982.txt", "475f0b97618c0cb1e9e3ba19de3558117ef042fc69dbe01cb62b8e9745a069d3"),
  ("constitution-history/edition-2004.txt", "d8deb870558057f3b9297a917a195ff300879a8eda713cbe5787798afbe87385"),
  ("constitution-history/edition-2018.txt", "68431ae41b965d0f9c2c06588f0933873c91c6b7e8de1987f865a63485804cdb")
]

def lookup? (locator : String) : Option String := pins.lookup locator

end CnLaw.CorpusTextPins
