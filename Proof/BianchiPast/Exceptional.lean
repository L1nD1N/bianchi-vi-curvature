module
public import BianchiPast.Dimension

@[expose] public section

/-! # Exact characterization and dimension bound for exceptional initial data -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


/-- The past limit set lies in the catalogue if and only if the
normalized real Kretschmann contraction tends to zero. -/
theorem catalogue_iff {f : ℝ → State} (h : Path f) (hs : Sector (f 0)) :
    (∀ q, Acc f q → Catalogue q) ↔ Vanishes f := by
  constructor
  · intro hl
    have hh : Approach f := ⟨h,hs,hl⟩
    rw [dichotomy h hs]
    rcases hh.alternatives with h1|h2
    · exact Or.inr (ToWave.limit ⟨hh,h1⟩)
    · exact Or.inl (hh.rt_only h2)
  · intro hv
    exact (approach_of_tendsto h hs (h.normalize.mp hv)).list

def exceptional : Set State :=
  {q | Sector q ∧ ∃ f, Path f ∧ f 0 = q ∧ Vanishes f}

def rtSet : Set State := {q | Sector q ∧ RobinsonTrautman q}

lemma one_rt : rtSet.Subsingleton := by
  rintro q ⟨⟨_,ha,hr⟩,hx,hz,hb,hn,ha',hr'⟩ u ⟨⟨_,ua,ur⟩,ux,uz,ub,un,ua',ur'⟩
  have he : q 5 = u 5 := (sq_eq_sq₀ ha.le ua.le).mp (by linarith)
  have he' : q 2 = u 2 := (sq_eq_sq₀ hr.le ur.le).mp (by linarith)
  ext i
  fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk] <;> linarith

theorem exceptional_eq :
    exceptional = rtSet ∪ ({q | Sector q} ∩ approaching) := by
  ext q
  constructor
  · rintro ⟨hs,f,hf,rfl,hv⟩
    rcases (dichotomy hf hs).mp hv with ht|hw
    · exact Or.inl ⟨hs,ht⟩
    · exact Or.inr ⟨hs,f,hf,rfl,hw⟩
  · rintro (⟨hs,hrt⟩|⟨hs,f,hf,rfl,hw⟩)
    · obtain ⟨f,hf,rfl⟩ := path_through hs.1
      exact ⟨hs,f,hf,rfl,(dichotomy hf hs).mpr (Or.inl hrt)⟩
    · exact ⟨hs,f,hf,rfl,(dichotomy hf hs).mpr (Or.inr hw)⟩

theorem exceptional_dim : dimH exceptional ≤ 2 := by
  rw [exceptional_eq,dimH_union,one_rt.dimH_zero]
  exact max_le (by norm_num) ((dimH_mono inter_subset_right).trans approaching_dim)

end BianchiPast
