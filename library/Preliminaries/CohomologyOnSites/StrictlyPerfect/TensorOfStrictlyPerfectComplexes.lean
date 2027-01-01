/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/TensorOfStrictlyPerfectComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one isomorphism `M ⊗ O ≅ M` instead
of two; docstrings; proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# The tensor product of strictly perfect complexes

Let `(C, O)` be a ringed site. The tensor product of two direct summands of finite free `O`-modules
is a direct summand of a finite free module, and the tensor product of two strictly perfect
complexes is strictly perfect.

## Main definitions

* `DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoLeft`,
  `DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoRight`: the isomorphisms `O ⊗ M ≅ M` and
  `M ⊗ O ≅ M`.
* `DCAG.SheafOfModules.Tensor.tensorBicomplex`: the double complex with the terms `K^p ⊗ L^q`.

## Main results

* `DCAG.SheafOfModules.Tensor.isDirectSummandOfFiniteFree_tensor`
* `DCAG.SheafOfModules.Tensor.isStrictlyPerfect_tensorComplex`: the tensor product of strictly
  perfect complexes is strictly perfect ([Stacks, Tag 09J8]).

## References

* [Stacks Project, Tag 09J8](https://stacks.math.columbia.edu/tag/09J8)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace DCAG.SheafOfModules.Tensor

/-- A finite direct sum of finite direct sums of copies of `X` is a finite direct sum of copies of
`X`. -/
theorem exists_iteratedBiproduct_iso {A : Type*} [Category* A] [Preadditive A]
    [HasFiniteBiproducts A] (X : A) {ι : Type} [Finite ι] (n : ι → ℕ) :
    ∃ N : ℕ, Nonempty ((⨁ fun i ↦ ⨁ (fun _ : Fin (n i) ↦ X)) ≅ ⨁ (fun _ : Fin N ↦ X)) := by
  classical
  let _ := Fintype.ofFinite ι
  exact ⟨Fintype.card (Σ i, Fin (n i)),
    ⟨biproductBiproductIso (fun i ↦ Fin (n i)) (fun _ _ ↦ X) ≪≫
      (biproduct.reindex (Fintype.equivFin (Σ i, Fin (n i))).symm (fun _ ↦ X)).symm⟩⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Sheaves of modules have finite direct sums. -/
local instance hasFiniteBiproducts_sheafOfModules :
    HasFiniteBiproducts (SheafOfModules.{w} (ringSheaf R)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-! ### The unit -/

/-- The tensor product of presheaves of modules, whose sheafification is the tensor product of
sheaves. -/
local instance monoidalPresheavesOfModules :
    MonoidalCategory (PresheafOfModules.{w} (ringSheaf R).obj) :=
  inferInstanceAs (MonoidalCategory
    (PresheafOfModules.{w} (R.obj ⋙ forget₂ CommRingCat RingCat)))

/-- The isomorphism `O ⊗ M ≅ M`. -/
def sheafTensorUnitIsoLeft (M : SheafOfModules.{w} (ringSheaf R)) :
    ((sheafTensor R).obj (SheafOfModules.unit (ringSheaf R))).obj M ≅ M :=
  (sheafification R).mapIso (λ_ M.val) ≪≫ (asIso (sheafificationForgetAdjunction R).counit).app M

/-- The isomorphism `M ⊗ O ≅ M`. -/
def sheafTensorUnitIsoRight (M : SheafOfModules.{w} (ringSheaf R)) :
    ((sheafTensor R).obj M).obj (SheafOfModules.unit (ringSheaf R)) ≅ M :=
  (sheafification R).mapIso (ρ_ M.val) ≪≫ (asIso (sheafificationForgetAdjunction R).counit).app M

/-- The isomorphism `M ⊗ O ≅ M` is natural. -/
@[reassoc (attr := simp)]
theorem sheafTensorUnitIsoRight_naturality {M M' : SheafOfModules.{w} (ringSheaf R)}
    (f : M ⟶ M') :
    ((sheafTensor R).map f).app (SheafOfModules.unit (ringSheaf R)) ≫
        (sheafTensorUnitIsoRight R M').hom =
      (sheafTensorUnitIsoRight R M).hom ≫ f := by
  let S := sheafification R
  let ε := (sheafificationForgetAdjunction R).counit
  have h₁ : S.map (f.val ▷ (SheafOfModules.unit (ringSheaf R)).val) ≫ S.map (ρ_ M'.val).hom =
      S.map (ρ_ M.val).hom ≫ S.map f.val :=
    (S.map_comp _ _).symm.trans ((congrArg S.map (rightUnitor_naturality f.val)).trans
      (S.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε.app M') h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (S.map (ρ_ M.val).hom ≫ ·) (ε.naturality f)).trans
      (Category.assoc _ _ _).symm)))

/-! ### Finite free modules -/

/-- The free module on `n` generators is the direct sum of `n` copies of `O`. -/
def freeIsoBiproductFin (n : ℕ) :
    SheafOfModules.free (R := ringSheaf R) (ULift.{w} (Fin n)) ≅
      ⨁ (fun _ : Fin n ↦ SheafOfModules.unit (ringSheaf R)) :=
  Sigma.whiskerEquiv (f := fun _ : ULift.{w} (Fin n) ↦ SheafOfModules.unit (ringSheaf R))
      (g := fun _ : Fin n ↦ SheafOfModules.unit (ringSheaf R)) Equiv.ulift
      (fun _ ↦ Iso.refl _) ≪≫
    (biproduct.isoCoproduct (fun _ : Fin n ↦ SheafOfModules.unit (ringSheaf R))).symm

/-- A module is a direct summand of a finite free module if and only if it is a retract of a direct
sum of copies of `O` over some `Fin n`. -/
theorem isDirectSummandOfFiniteFree_iff_retract_biproduct
    (F : SheafOfModules.{w} (ringSheaf R)) :
    IsDirectSummandOfFiniteFree (ringSheaf R) F ↔
      ∃ n : ℕ, Nonempty (Retract F
        (⨁ (fun _ : Fin n ↦ SheafOfModules.unit (ringSheaf R)))) := by
  rw [isDirectSummandOfFiniteFree_iff_free]
  constructor
  · rintro ⟨n, i, r, hir⟩
    exact ⟨n, ⟨(⟨i, r, hir⟩ : Retract _ _).trans (freeIsoBiproductFin R n).retract⟩⟩
  · rintro ⟨n, ⟨ret⟩⟩
    obtain ⟨i, r, h⟩ := ret.trans (freeIsoBiproductFin R n).symm.retract
    exact ⟨n, i, r, h⟩

/-- A finite direct sum of direct summands of finite free modules is one. -/
theorem isDirectSummandOfFiniteFree_biproduct {ι : Type} [Finite ι]
    (M : ι → SheafOfModules.{w} (ringSheaf R)) [HasBiproduct M]
    (hM : ∀ i, IsDirectSummandOfFiniteFree (ringSheaf R) (M i)) :
    IsDirectSummandOfFiniteFree (ringSheaf R) (⨁ M) := by
  classical
  choose n ret using fun i ↦
    (isDirectSummandOfFiniteFree_iff_retract_biproduct R (M i)).mp (hM i)
  let r : ∀ i, Retract (M i) (⨁ fun _ : Fin (n i) ↦ SheafOfModules.unit (ringSheaf R)) :=
    fun i ↦ (ret i).some
  have hr : Retract (⨁ M)
      (⨁ fun i ↦ ⨁ (fun _ : Fin (n i) ↦ SheafOfModules.unit (ringSheaf R))) :=
    ⟨biproduct.map (fun i ↦ (r i).i), biproduct.map (fun i ↦ (r i).r), by
      ext i
      simp [Retract.retract]⟩
  obtain ⟨N, ⟨e⟩⟩ := exists_iteratedBiproduct_iso (SheafOfModules.unit (ringSheaf R)) n
  exact (isDirectSummandOfFiniteFree_iff_retract_biproduct R _).mpr
    ⟨N, ⟨hr.trans e.retract⟩⟩

/-- A direct sum of direct summands of finite free modules, all but finitely many of which are zero,
is one. -/
theorem isDirectSummandOfFiniteFree_of_cofan {ι : Type}
    (M : ι → SheafOfModules.{w} (ringSheaf R)) (c : Cofan M) (hc : IsColimit c)
    (hfin : {i | ¬ IsZero (M i)}.Finite)
    (hM : ∀ i, IsDirectSummandOfFiniteFree (ringSheaf R) (M i)) :
    IsDirectSummandOfFiniteFree (ringSheaf R) c.pt := by
  classical
  let s := {i | ¬ IsZero (M i)}
  let _ : Fintype s := hfin.fintype
  let N : s → SheafOfModules.{w} (ringSheaf R) := fun i ↦ M i.1
  let t : Cofan M := Cofan.mk (⨁ N)
    (fun i ↦ if hi : i ∈ s then biproduct.ι N ⟨i, hi⟩ else 0)
  have ht : IsColimit t := by
    refine Cofan.IsColimit.mk t (fun d ↦ biproduct.desc (fun i ↦ d.inj i.1)) ?_ ?_
    · intro d i
      by_cases hi : i ∈ s
      · simp [t, hi]
      · have hzero : IsZero (M i) := by simpa [s] using hi
        exact hzero.eq_of_src _ _
    · intro d f hf
      refine biproduct.hom_ext' _ _ fun i ↦ ?_
      simpa [t, i.2] using hf i.1
  exact IsDirectSummandOfFiniteFree.of_iso (ringSheaf R) (hc.coconePointUniqueUpToIso ht)
    (isDirectSummandOfFiniteFree_biproduct R N (fun i ↦ hM i.1))

variable [∀ M, ((sheafTensor.{u, v, w, w, w} R).obj M).Additive]

/-- The tensor product `O^a ⊗ O^b` is a finite direct sum of copies of `O`. -/
theorem exists_biproductUnit_tensor_iso (a b : ℕ) :
    ∃ N : ℕ, Nonempty
      (((sheafTensor R).obj (⨁ fun _ : Fin a ↦ SheafOfModules.unit (ringSheaf R))).obj
        (⨁ fun _ : Fin b ↦ SheafOfModules.unit (ringSheaf R)) ≅
          ⨁ (fun _ : Fin N ↦ SheafOfModules.unit (ringSheaf R))) := by
  classical
  let A := ⨁ fun _ : Fin a ↦ SheafOfModules.unit (ringSheaf R)
  let T := (sheafTensor R).obj A
  obtain ⟨N, ⟨e⟩⟩ := exists_iteratedBiproduct_iso (SheafOfModules.unit (ringSheaf R))
    (fun _ : Fin b ↦ a)
  exact ⟨N, ⟨T.mapBiproduct (fun _ : Fin b ↦ SheafOfModules.unit (ringSheaf R)) ≪≫
    biproduct.mapIso (fun _ : Fin b ↦ sheafTensorUnitIsoRight R A) ≪≫ e⟩⟩

/-- The tensor product of two direct summands of finite free modules is one. -/
theorem isDirectSummandOfFiniteFree_tensor
    (M N : SheafOfModules.{w} (ringSheaf R))
    (hM : IsDirectSummandOfFiniteFree (ringSheaf R) M)
    (hN : IsDirectSummandOfFiniteFree (ringSheaf R) N) :
    IsDirectSummandOfFiniteFree (ringSheaf R) (((sheafTensor R).obj M).obj N) := by
  obtain ⟨a, ⟨rM⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract_biproduct R M).mp hM
  obtain ⟨b, ⟨rN⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract_biproduct R N).mp hN
  obtain ⟨P, ⟨e⟩⟩ := exists_biproductUnit_tensor_iso R a b
  have h₁ : Retract (((sheafTensor R).obj M).obj N)
      (((sheafTensor R).obj M).obj
        (⨁ fun _ : Fin b ↦ SheafOfModules.unit (ringSheaf R))) :=
    rN.map ((sheafTensor R).obj M)
  have h₂ : Retract
      (((sheafTensor R).obj M).obj (⨁ fun _ : Fin b ↦ SheafOfModules.unit (ringSheaf R)))
      (((sheafTensor R).obj (⨁ fun _ : Fin a ↦ SheafOfModules.unit (ringSheaf R))).obj
        (⨁ fun _ : Fin b ↦ SheafOfModules.unit (ringSheaf R))) :=
    rM.map ((sheafTensor R).flip.obj (⨁ fun _ : Fin b ↦ SheafOfModules.unit (ringSheaf R)))
  exact (isDirectSummandOfFiniteFree_iff_retract_biproduct R _).mpr
    ⟨P, ⟨(h₁.trans h₂).trans e.retract⟩⟩

variable [(sheafTensor.{_, _, _, w, w} R).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{w} (ringSheaf R)) (ComplexShape.up ℤ)),
    K₁.HasMapBifunctor K₂ (sheafTensor R) (ComplexShape.up ℤ)]

/-- The double complex with the terms `K^p ⊗ L^q`, whose total complex is `K ⊗ L`. -/
abbrev tensorBicomplex (K L : CochainComplex (SheafOfModules.{w} (ringSheaf R)) ℤ) :
    HomologicalComplex₂ (SheafOfModules.{w} (ringSheaf R))
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((sheafTensor R).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L

/-- **Tag 09J8.** The tensor product of two strictly perfect complexes is strictly perfect. -/
@[stacks 09J8]
theorem isStrictlyPerfect_tensorComplex
    (K L : CochainComplex (SheafOfModules.{w} (ringSheaf R)) ℤ)
    (hK : IsStrictlyPerfect (ringSheaf R) K) (hL : IsStrictlyPerfect (ringSheaf R) L) :
    IsStrictlyPerfect (ringSheaf R) (((tensorComplex R).obj K).obj L) := by
  classical
  let Z := tensorBicomplex R K L
  let s := {i : ℤ | ¬ IsZero (K.X i)}
  let t := {i : ℤ | ¬ IsZero (L.X i)}
  have hz (p q : ℤ) (h : ¬ (p ∈ s ∧ q ∈ t)) : IsZero ((Z.X p).X q) := by
    rcases not_and_or.mp h with hp | hq
    · have hp : IsZero (K.X p) := by simpa [s] using hp
      exact ((sheafTensor R).flip.obj (L.X q)).map_isZero hp
    · have hq : IsZero (L.X q) := by simpa [t] using hq
      exact ((sheafTensor R).obj (K.X p)).map_isZero hq
  refine ⟨?_, ?_⟩
  · apply (hK.bounded.image2 (· + ·) hL.bounded).subset
    intro n hn
    by_contra hnot
    refine hn (DCAG.TotalComplexQuasiIso.isZero_cofan_pt _
      (Z.toGradedObject.isColimitCofanMapObj _ n) ?_)
    rintro ⟨⟨p, q⟩, hpq⟩
    exact hz p q fun h ↦ hnot ⟨p, h.1, q, h.2, hpq⟩
  · intro n
    apply isDirectSummandOfFiniteFree_of_cofan R _ _
      (Z.toGradedObject.isColimitCofanMapObj _ n)
    · apply ((hK.bounded.prod hL.bounded).preimage
        (f := fun i : {pq : ℤ × ℤ | pq.1 + pq.2 = n} ↦ i.1) Subtype.val_injective.injOn).subset
      rintro ⟨⟨p, q⟩, hpq⟩ h
      change p ∈ s ∧ q ∈ t
      by_contra hh
      exact h (hz p q hh)
    · rintro ⟨⟨p, q⟩, hpq⟩
      exact isDirectSummandOfFiniteFree_tensor R (K.X p) (L.X q)
        (hK.termDirectSummand p) (hL.termDirectSummand q)

end DCAG.SheafOfModules.Tensor

end
