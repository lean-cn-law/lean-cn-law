namespace Anchored20
open Parse20
def w1176 : List (Tok Nat) := [.read 0, .read 1, .join .conj, .read 2, .join .conj, .read 3, .read 4, .join .alt, .join .exceptIf]
def w658 : List (Tok Nat) := [.read 0, .read 1, .read 2, .join .alt, .join .exceptIf]
def w90 : List (Tok Nat) := [.read 0, .read 1, .join .exceptIf]
def w189 : List (Tok Nat) := [.read 0, .read 1, .flip, .join .conj, .read 2, .join .conj]
end Anchored20
