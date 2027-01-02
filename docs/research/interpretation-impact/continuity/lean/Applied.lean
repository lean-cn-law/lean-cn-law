import Frozen
namespace Applied
open Frozen
def dAaligned : List Row := [(0, 0), (1, 6), (2, 0), (3, 6), (4, 5), (5, 7), (6, 0), (7, 6)]
def rAaligned : List Row := [(0, 0), (1, 6), (2, 0), (3, 6), (4, 5), (5, 7), (6, 0), (7, 6)]
theorem minAaligned : optimalRows dAaligned rAaligned 8 :=
  fewest _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
def dFaligned : List Row := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 5), (11, 0), (12, 6), (13, 0), (14, 6), (15, 0)]
def rFaligned : List Row := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 5), (11, 0), (12, 6), (13, 0), (14, 6), (15, 0)]
theorem minFaligned : optimalRows dFaligned rFaligned 16 :=
  fewest _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
def dF2aligned : List Row := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 5), (11, 0), (12, 6), (13, 0), (14, 6), (15, 0)]
def rF2aligned : List Row := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 5), (11, 0), (12, 6), (13, 0), (14, 6), (15, 0)]
theorem minF2aligned : optimalRows dF2aligned rF2aligned 16 :=
  fewest _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
def dWraw : List Row := [(0, 0), (1, 0), (2, 0), (2, 0), (2, 0), (3, 0), (3, 0), (3, 0), (4, 0), (4, 0), (4, 0), (5, 0), (5, 0), (5, 0), (6, 0), (7, 6), (8, 5), (8, 5), (8, 5), (9, 5), (9, 5), (9, 5), (10, 0), (10, 5), (10, 5), (11, 0), (11, 0), (11, 5)]
theorem conflictW : ∀ b, ¬Policy.attainable (tableModel dWraw) dWraw b :=
  blocked _ 10 0 5 (by decide) (by decide) (by decide)
def dWaligned : List Row := [(0, 0), (1, 0), (4, 0), (3, 0), (2, 0), (5, 0), (4, 0), (3, 0), (6, 0), (5, 0), (4, 0), (7, 0), (6, 0), (5, 0), (8, 0), (9, 6), (12, 5), (11, 5), (10, 5), (13, 5), (12, 5), (11, 5), (14, 0), (13, 5), (12, 5), (15, 0), (14, 0), (13, 5)]
def rWaligned : List Row := [(0, 0), (1, 0), (4, 0), (3, 0), (2, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 6), (12, 5), (11, 5), (10, 5), (13, 5), (14, 0), (15, 0)]
theorem minWaligned : optimalRows dWaligned rWaligned 16 :=
  fewest _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
end Applied
