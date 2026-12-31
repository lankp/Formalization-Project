/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Preliminaries.DerivedCategories.Abelian.GrothendieckAxioms.CountableCoproducts
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.HomotopyColimit

/-!
# Derived colimits and colimits

Let `K₀ ⟶ K₁ ⟶ ⋯` be a sequence in a pre-triangulated category `D` with derived colimit `K`, see
`CategoryTheory.Pretriangulated.IsHomotopyColimit`.  A homological functor `H` that commutes with
countable direct sums sends `K` to `colim H(Kₙ)`.

Let `A` be an abelian category with exact colimits over `ℕ`.  In the derived category `D(A)` the
colimit of a sequence of complexes is a derived colimit of the sequence.

## Main results

* `CategoryTheory.Pretriangulated.exists_iso_colimit_of_isHomotopyColimit`: `H(K) = colim H(Kₙ)`.
* `CategoryTheory.Pretriangulated.exists_iso_colimit_preadditiveCoyoneda_of_isHomotopyColimit`: the
  case `H = Hom(L, -)`.
* `DerivedCategory.isHomotopyColimitWith_Q_obj_colimit`: the colimit of a sequence of complexes is
  a derived colimit.

## References

* [Stacks Project, Tag 0CRK](https://stacks.math.columbia.edu/tag/0CRK)
* [Stacks Project, Tag 094A](https://stacks.math.columbia.edu/tag/094A)
* [Stacks Project, Tag 0949](https://stacks.math.columbia.edu/tag/0949)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe w v' u' v u

/-- An additive functor `G` that commutes with countable direct sums sends the map
`1 - f : ∐ₙ Kₙ ⟶ ∐ₙ Kₙ` of a sequence to a monomorphism if its values lie in an abelian category
with exact colimits over `ℕ`. -/
private lemma mono_map_oneSubShift {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Abelian D] [HasColimitsOfShape ℕ D] [HasExactColimitsOfShape ℕ D] (F : ℕ ⥤ C)
    [HasCoproduct F.obj] (G : C ⥤ D) [G.Additive] [PreservesColimitsOfShape (Discrete ℕ) G] :
    Mono (G.map (oneSubShift F)) := by
  have := hasCountableCoproducts_of_hasColimitsOfShape_nat (A := D)
  have := mono_oneSubShift (F ⋙ G)
  have h := oneSubShift_comp_sigmaComparison G F
  have : Mono (sigmaComparison G F.obj ≫ G.map (oneSubShift F)) := h ▸ mono_comp _ _
  rw [← IsIso.inv_hom_id_assoc (sigmaComparison G F.obj) (G.map (oneSubShift F))]
  infer_instance

namespace CategoryTheory.Pretriangulated

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

section Homological

variable {A : Type u'} [Category.{v'} A] [Abelian A] [HasColimitsOfShape ℕ A]
  [HasExactColimitsOfShape ℕ A] (F : ℕ ⥤ D) [HasCoproduct F.obj] (H : D ⥤ A) [H.IsHomological]
  [PreservesColimitsOfShape (Discrete ℕ) H] {K : D} (p : ∐ F.obj ⟶ K)
  (q : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧)

include q in
private lemma epi_map_of_isHomotopyColimit
    (hK : Triangle.mk (oneSubShift F) p q ∈ distTriang D) : Epi (H.map p) := by
  have h := rot_of_distTriang _ hK
  refine (H.map_distinguished_exact _ h).epi_f
    ((H.map_distinguished_exact _ (rot_of_distTriang _ h)).mono_g_iff.1 ?_)
  have : Mono (H.map ((oneSubShift F)⟦(1 : ℤ)⟧')) :=
    mono_map_oneSubShift F (shiftFunctor D (1 : ℤ) ⋙ H)
  have h' : H.map (-(oneSubShift F)⟦(1 : ℤ)⟧') = -H.map ((oneSubShift F)⟦(1 : ℤ)⟧') := H.map_neg
  have : Mono (H.map (-(oneSubShift F)⟦(1 : ℤ)⟧')) := h' ▸ inferInstance
  exact this

/-- Let `F` be a sequence of objects `Kₙ` of `D`, and let `H : D ⥤ A` be a homological functor that
commutes with countable direct sums, where `A` has exact colimits over `ℕ`.  If `K` is a derived
colimit of the sequence, given by `p : ∐ₙ Kₙ ⟶ K`, then `colimₙ H(Kₙ) ≅ H(K)`, and the map
`H(Kₙ) ⟶ H(K)` is that of `Kₙ ⟶ K`. -/
@[stacks 0CRK]
theorem exists_iso_colimit_of_isHomotopyColimit
    (hK : Triangle.mk (Limits.Sigma.desc fun n ↦ Limits.Sigma.ι F.obj n -
        F.map (homOfLE (Nat.le_succ n)) ≫ Limits.Sigma.ι F.obj (n + 1)) p q ∈ distTriang D) :
    ∃ e : colimit (F ⋙ H) ≅ H.obj K, ∀ n : ℕ,
      colimit.ι (F ⋙ H) n ≫ e.hom = H.map (Limits.Sigma.ι F.obj n ≫ p) := by
  have := hasCountableCoproducts_of_hasColimitsOfShape_nat (A := A)
  have := epi_map_of_isHomotopyColimit F H p q hK
  have := epi_sigmaToColimit (F ⋙ H)
  let e : Arrow.mk (oneSubShift (F ⋙ H)) ≅ Arrow.mk (H.map (oneSubShift F)) :=
    Arrow.isoMk (asIso (sigmaComparison H F.obj)) (asIso (sigmaComparison H F.obj))
      (oneSubShift_comp_sigmaComparison H F).symm
  let h₁ := (exact_oneSubShift_sigmaToColimit (F ⋙ H)).gIsCokernel
  have hE : (ShortComplex.mk (H.map (oneSubShift F)) (H.map p) _).Exact :=
    H.map_distinguished_exact _ hK
  let h₂ := hE.gIsCokernel
  refine ⟨CokernelCofork.mapIsoOfIsColimit h₁ h₂ e, fun n ↦ ?_⟩
  have h : sigmaToColimit (F ⋙ H) ≫ (CokernelCofork.mapIsoOfIsColimit h₁ h₂ e).hom =
      sigmaComparison H F.obj ≫ H.map p := CokernelCofork.π_mapOfIsColimit h₁ _ e.hom
  exact ((congrArg (· ≫ _) (ι_sigmaToColimit (F ⋙ H) n).symm).trans (Category.assoc _ _ _)).trans
    ((congrArg _ h).trans ((ι_comp_sigmaComparison_assoc H F.obj n _).trans (H.map_comp _ _).symm))

end Homological

/-- Let `F` be a sequence of objects `Lₙ` of `D`, and let `K` be an object such that `Hom(K, -)`
commutes with countable direct sums.  If `L` is a derived colimit of the sequence, given by
`p : ∐ₙ Lₙ ⟶ L`, then `colimₙ Hom(K, Lₙ) ≅ Hom(K, L)`, by the composition with `Lₙ ⟶ L`. -/
@[stacks 094A]
theorem exists_iso_colimit_preadditiveCoyoneda_of_isHomotopyColimit
    (F : ℕ ⥤ D) [HasCoproduct F.obj] (K : D)
    [PreservesColimitsOfShape (Discrete ℕ) (preadditiveCoyoneda.obj (Opposite.op K))]
    {L : D} (p : ∐ F.obj ⟶ L) (q : L ⟶ (∐ F.obj)⟦(1 : ℤ)⟧)
    (hL : Triangle.mk (Limits.Sigma.desc fun n ↦ Limits.Sigma.ι F.obj n -
        F.map (homOfLE (Nat.le_succ n)) ≫ Limits.Sigma.ι F.obj (n + 1)) p q ∈ distTriang D) :
    ∃ e : colimit (F ⋙ preadditiveCoyoneda.obj (Opposite.op K)) ≅
        (preadditiveCoyoneda.obj (Opposite.op K)).obj L, ∀ n : ℕ,
      colimit.ι (F ⋙ preadditiveCoyoneda.obj (Opposite.op K)) n ≫ e.hom =
        (preadditiveCoyoneda.obj (Opposite.op K)).map (Limits.Sigma.ι F.obj n ≫ p) :=
  exists_iso_colimit_of_isHomotopyColimit F (preadditiveCoyoneda.obj (Opposite.op K)) p q hL

end CategoryTheory.Pretriangulated

/-- Let `A` be an abelian category with exact colimits over `ℕ`.  The colimit of a sequence `Lₙ` of
complexes of `A` is a derived colimit of the sequence in the derived category `D(A)`, with the
images of the maps `Lₙ ⟶ colim Lₙ`. -/
@[stacks 0949]
theorem DerivedCategory.isHomotopyColimitWith_Q_obj_colimit {A : Type u} [Category.{v} A]
    [Abelian A] [HasDerivedCategory.{w} A] [HasColimitsOfShape ℕ A]
    [HasExactColimitsOfShape ℕ A] (L : ℕ ⥤ CochainComplex A ℤ)
    [HasCoproduct (L ⋙ DerivedCategory.Q).obj] :
    IsHomotopyColimitWith (L ⋙ DerivedCategory.Q) (DerivedCategory.Q.obj (colimit L))
      (fun n ↦ DerivedCategory.Q.map (colimit.ι L n)) := by
  have := hasCountableCoproducts_of_hasColimitsOfShape_nat (A := A)
  have := countableAB4_of_hasExactColimitsOfShape_nat (A := A)
  have := DerivedCategory.preservesColimitsOfShape_discrete_Q A ℕ
  have hS := shortExact_oneSubShift_sigmaToColimit L
  have : HasCoproduct fun n ↦ DerivedCategory.Q.obj (L.obj n) :=
    ‹HasCoproduct (L ⋙ DerivedCategory.Q).obj›
  let e := asIso (sigmaComparison (DerivedCategory.Q (C := A)) L.obj)
  refine ⟨e.hom ≫ DerivedCategory.Q.map (sigmaToColimit L), DerivedCategory.triangleOfSESδ hS ≫
    e.inv⟦(1 : ℤ)⟧', ?_, fun n ↦ ?_⟩
  · refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _
      (Triangle.isoMk _ _ e e (Iso.refl _) (oneSubShift_comp_sigmaComparison DerivedCategory.Q L)
        (Category.comp_id _) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg _ ((Functor.map_comp _ _ _).symm.trans
      ((congrArg _ e.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _)))).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (ι_comp_sigmaComparison_assoc DerivedCategory.Q L.obj n _).trans
      ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg _ (ι_sigmaToColimit L n)))
