import Bulletin
open Bulletin
#eval show IO Unit from do
  for t in [20201231,20210101,20210102,20260814,20260815,20260816] do
    for i in [9,20,123,136,139,204,10,205] do
      for a in [0,1,2] do
        IO.println s!"{t}|{i}|{a}|{hit notices t (i,a)}"
