module
public import BianchiZero.Linear

@[expose] public section

/-! # The finite Macaulay slice

The weight of a monomial is i+j+2k, and its z-degree is j. -/
namespace BianchiZero.Cert

abbrev Exp := ℕ × ℕ × ℕ
abbrev Form := List (ℤ × ℕ × Exp)

def weight (e : Exp) := e.1 + e.2.1 + 2*e.2.2
def shift (u v : Exp) : Exp := (u.1+v.1, u.2.1+v.2.1,u.2.2+v.2.2)

def translated (u : Exp) (p : Form) : Form := p.map fun (c,k,e) => (c,k,shift u e)

def encode (e : Exp) : Ix :=
  let offs := [[0,9,17,24],[30,37,43,48],[52,57,61,64],[66,69,71],[72]]
  let n := (offs.getD e.2.2 []).getD e.2.1 0 + e.1
  ⟨n % 73, Nat.mod_lt _ (by decide)⟩

def pack (p : Form) : Row := p.map fun (c,k,e) => (c,k,encode e)

def Ok (table : List Exp) (p : Form) : Prop :=
  p.map (fun (_,_,e) => table.getD (encode e).val (0,0,0)) = p.map (·.2.2)

noncomputable section

def run (t : ℝ) (M : Exp → ℝ) : Form → ℝ
  | [] => 0
  | (a,k,e)::p => a * t^k * M e + run t M p

lemma packed (t : ℝ) (M : Exp → ℝ) (p : Form) {tab : List Exp} (h : Ok tab p) :
    evalR t (fun i => M (tab.getD i.val (0,0,0))) (pack p) = run t M p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨c,k,e⟩ := a
    unfold Ok at h
    simp only [List.map_cons, List.cons.injEq] at h
    change (c : ℝ) * t^k * M (tab.getD (encode e).val (0,0,0)) +
      evalR t _ (pack p) = _
    rw [h.1, ih h.2, run]

end
end BianchiZero.Cert
