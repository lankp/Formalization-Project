/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/InvertibleRingKunneth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.InvertibleRingSplitting

/-!
# The cohomology of a tensor inverse

Let `Z` and `Z'` be complexes of modules over a commutative ring `R` with zero differentials and
with `Z ⊗ Z'` homotopy equivalent to the unit. Let idempotents `f_n` and `g_n` of `R` act on `Z` and
`Z'` as the projections to the degrees. Then `g_{-n} = f_n`, and `Zⁿ ⊗ Z'⁻ⁿ` is the direct factor
`f_n R` of `R`.

## Main definitions

* `DerivedCategory.Invertible.homologyIsoXOfDEqZero`: the cohomology of a complex with zero
  differentials.
* `DerivedCategory.Invertible.degreeZeroIsoOfHomotopyEquiv`: the part of `Z ⊗ Z'` in degree zero is
  `R`.
* `DerivedCategory.Invertible.tensorIsoSplitObjOfIso`: the isomorphism of `Zⁿ ⊗ Z'⁻ⁿ` with `f_n R`.

## Main results

* `DerivedCategory.Invertible.eq_neg_of_complete`: the equality `g_{-n} = f_n`.

## References

* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace DerivedCategory.Invertible

variable {R : Type u} [CommRing R]

/-- The tensor product of two complexes with zero differentials has zero differentials. -/
theorem mapBifunctor_d_eq_zero (F F' : ℤ → ModuleCat.{u} R) (i j : ℤ) :
    (HomologicalComplex.mapBifunctor (CochainComplex.zeroDifferentialComplex F)
      (CochainComplex.zeroDifferentialComplex F') (curriedTensor (ModuleCat.{u} R))
      (ComplexShape.up ℤ)).d i j = 0 := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  rw [Limits.comp_zero, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ (rfl : (ComplexShape.up ℤ).Rel p (p + 1)),
    HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ (rfl : (ComplexShape.up ℤ).Rel q (q + 1))]
  simp only [CochainComplex.zeroDifferentialComplex, Functor.map_zero, NatTrans.app_zero,
    Limits.zero_comp]
  exact (congrArg₂ (· + ·) (smul_zero _) (smul_zero _)).trans (add_zero 0)

/-- The cohomology of a complex with zero differentials is the complex. -/
def homologyIsoXOfDEqZero {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)
    (hd : ∀ i j, K.d i j = 0) (i : ℤ) : K.homology i ≅ K.X i :=
  (K.isoHomologyπ (i - 1) i (by simp) (hd _ _)).symm ≪≫ K.iCyclesIso i (i + 1) (by simp) (hd _ _)

/-- The multiplication by a scalar commutes with linear maps. -/
@[reassoc]
theorem scalarNatTrans_naturality (r : R) {A B : ModuleCat.{u} R} (g : A ⟶ B) :
    (scalarNatTrans r).app A ≫ g = g ≫ (scalarNatTrans r).app B :=
  ((scalarNatTrans r).naturality g).symm

/-- The multiplication by `a b` on a tensor product is the tensor product of those by `a` and `b`.
-/
theorem scalarNatTrans_app_tensorObj (a b : R) (A B : ModuleCat.{u} R) :
    (scalarNatTrans (a * b)).app (A ⊗ B) =
      (scalarNatTrans a).app A ⊗ₘ (scalarNatTrans b).app B := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
  change (a * b) • (x ⊗ₜ[R] y) = (a • x) ⊗ₜ[R] (b • y)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_comm, mul_smul,
    ← TensorProduct.smul_tmul']

/-- Let `f_n` and `g_n` act on `F` and `F'` as the projections to the degrees, and let the part of
the tensor product in degree zero be isomorphic to `R`. Then `f_n g_m = 0` for `m ≠ -n`. -/
theorem mul_eq_zero_of_ne_neg (F F' : ℤ → ModuleCat.{u} R) (f g : ℤ → R)
    (hf : ∀ n k, (scalarNatTrans (f n)).app (F k) = if k = n then 𝟙 _ else 0)
    (hg : ∀ n k, (scalarNatTrans (g n)).app (F' k) = if k = n then 𝟙 _ else 0)
    (Φ : (HomologicalComplex.mapBifunctor (CochainComplex.zeroDifferentialComplex F)
      (CochainComplex.zeroDifferentialComplex F') (curriedTensor (ModuleCat.{u} R))
      (ComplexShape.up ℤ)).X 0 ≅ ModuleCat.of R R) {n m : ℤ} (hnm : m ≠ -n) :
    f n * g m = 0 := by
  have h0 : (scalarNatTrans (f n * g m)).app ((HomologicalComplex.mapBifunctor
      (CochainComplex.zeroDifferentialComplex F) (CochainComplex.zeroDifferentialComplex F')
      (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)).X 0) = 0 := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
    rw [Limits.comp_zero, ← scalarNatTrans_naturality]
    have hpq' : p + q = 0 := hpq
    have : (scalarNatTrans (f n * g m)).app (F p ⊗ F' q) = 0 := by
      rw [scalarNatTrans_app_tensorObj, hf n p, hg m q]
      split_ifs with h1 h2
      · exact absurd (by lia) hnm
      · exact MonoidalPreadditive.tensor_zero _
      · exact MonoidalPreadditive.zero_tensor _
      · exact MonoidalPreadditive.zero_tensor _
    exact this ▸ Limits.zero_comp
  have h1 : (scalarNatTrans (f n * g m)).app (ModuleCat.of R R) = 0 := by
    rw [scalarNatTrans_app_eq_of_iso _ Φ.symm h0, Limits.zero_comp, Limits.comp_zero]
  have := congrArg (fun φ : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ φ.hom (1 : R)) h1
  rw [scalarNatTrans_app_apply] at this
  simpa using this

/-- If the tensor product of two complexes with zero differentials is homotopy equivalent to the
unit, its part in degree zero is `R`. -/
def degreeZeroIsoOfHomotopyEquiv (F F' : ℤ → ModuleCat.{u} R)
    (h : HomotopyEquiv (CochainComplex.zeroDifferentialComplex F ⊗
      CochainComplex.zeroDifferentialComplex F') (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))) :
    (HomologicalComplex.mapBifunctor (CochainComplex.zeroDifferentialComplex F)
      (CochainComplex.zeroDifferentialComplex F') (curriedTensor (ModuleCat.{u} R))
      (ComplexShape.up ℤ)).X 0 ≅ ModuleCat.of R R :=
  (homologyIsoXOfDEqZero _ (mapBifunctor_d_eq_zero F F') 0).symm ≪≫ h.toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))

/-- In the situation of `mul_eq_zero_of_ne_neg`, if the sums of the `f_n` and of the `g_n` are `1`,
then `g_{-n} = f_n`. -/
theorem eq_neg_of_complete (F F' : ℤ → ModuleCat.{u} R) (f g : ℤ → R) (S S' : Finset ℤ)
    (hfS : ∀ n ∉ S, f n = 0) (hgS : ∀ n ∉ S', g n = 0) (hf1 : ∑ n ∈ S, f n = 1)
    (hg1 : ∑ n ∈ S', g n = 1)
    (hf : ∀ n k, (scalarNatTrans (f n)).app (F k) = if k = n then 𝟙 _ else 0)
    (hg : ∀ n k, (scalarNatTrans (g n)).app (F' k) = if k = n then 𝟙 _ else 0)
    (Φ : (HomologicalComplex.mapBifunctor (CochainComplex.zeroDifferentialComplex F)
      (CochainComplex.zeroDifferentialComplex F') (curriedTensor (ModuleCat.{u} R))
      (ComplexShape.up ℤ)).X 0 ≅ ModuleCat.of R R) (n : ℤ) :
    g (-n) = f n := by
  have hz : ∀ m p, p ≠ -m → f m * g p = 0 := fun m p h ↦
    mul_eq_zero_of_ne_neg F F' f g hf hg Φ h
  have h1 : f n = f n * g (-n) := by
    calc f n = f n * ∑ p ∈ S', g p := by rw [hg1, mul_one]
      _ = ∑ p ∈ S', f n * g p := Finset.mul_sum _ _ _
      _ = f n * g (-n) := Finset.sum_eq_single _ (fun p _ hp ↦ hz n p hp) fun hm ↦ by
        rw [hgS _ hm, mul_zero]
  have h2 : g (-n) = f n * g (-n) := by
    calc g (-n) = (∑ m ∈ S, f m) * g (-n) := by rw [hf1, one_mul]
      _ = ∑ m ∈ S, f m * g (-n) := Finset.sum_mul _ _ _
      _ = f n * g (-n) := Finset.sum_eq_single _
        (fun m _ hmn ↦ hz m (-n) fun h ↦ hmn (neg_inj.mp h.symm)) fun hm ↦ by
        rw [hfS _ hm, zero_mul]
  rw [h2, ← h1]

/-- An isomorphism that commutes with two endomorphisms gives an isomorphism of their fixed parts.
-/
def splitObjIsoOfIso {C : Type*} [Category* C] [Preadditive C] [HasKernels C] {A B : C}
    (φ : A ≅ B) {p : A ⟶ A} {q : B ⟶ B} (h : φ.hom ≫ q = p ≫ φ.hom) :
    DCAG.Cohomology.InvertibleDerived.splitObj p ≅
      DCAG.Cohomology.InvertibleDerived.splitObj q :=
  kernel.mapIso _ _ φ φ (by rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    Category.id_comp, h])

section Summand

variable (F F' : ℤ → ModuleCat.{u} R) (n : ℤ)

/-- The tensor product of two complexes with zero differentials. It is an abbreviation, since it is
a complex of Mathlib. -/
abbrev zeroDiffTotal : CochainComplex (ModuleCat.{u} R) ℤ :=
  HomologicalComplex.mapBifunctor (CochainComplex.zeroDifferentialComplex F)
    (CochainComplex.zeroDifferentialComplex F') (curriedTensor (ModuleCat.{u} R))
    (ComplexShape.up ℤ)

/-- The degrees `n` and `-n` add up to zero. -/
theorem π_neg : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) (n, -n) = 0 := add_neg_cancel n

/-- The inclusion of `Fⁿ ⊗ F'⁻ⁿ` in the part of the tensor product in degree zero. It is an
abbreviation, since it is an inclusion of Mathlib. -/
abbrev summandι : F n ⊗ F' (-n) ⟶ (zeroDiffTotal F F').X 0 :=
  HomologicalComplex.ιMapBifunctor (CochainComplex.zeroDifferentialComplex F)
    (CochainComplex.zeroDifferentialComplex F') (curriedTensor (ModuleCat.{u} R))
    (ComplexShape.up ℤ) n (-n) 0 (π_neg n)

/-- The projection of the part of the tensor product in degree zero to `Fⁿ ⊗ F'⁻ⁿ`. -/
def summandπ : (zeroDiffTotal F F').X 0 ⟶ F n ⊗ F' (-n) :=
  HomologicalComplex.mapBifunctorDesc fun p q h ↦
    if hp : p = n then eqToHom (by
      subst hp
      have hq : q = -p := by
        have h' : p + q = 0 := h
        lia
      subst hq
      rfl) else 0

/-- The inclusion of the summand, followed by the projection, is the identity. -/
theorem summandι_summandπ : summandι F F' n ≫ summandπ F F' n = 𝟙 _ := by
  refine (HomologicalComplex.ι_mapBifunctorDesc (i₁ := n) (i₂ := -n) (h := π_neg n) ..).trans ?_
  rw [dite_eq_left rfl]
  exact eqToHom_refl _ _

end Summand

/-- The multiplication by a scalar on a tensor product is that on the first factor. -/
theorem scalarNatTrans_app_tensorObj_left (a : R) (A B : ModuleCat.{u} R) :
    (scalarNatTrans a).app (A ⊗ B) = (scalarNatTrans a).app A ▷ B := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
  change a • (x ⊗ₜ[R] y) = (a • x) ⊗ₜ[R] y
  rw [TensorProduct.smul_tmul']

section Summand

variable (F F' : ℤ → ModuleCat.{u} R) (n : ℤ)

/-- If `f_n` acts on `F` as the projection to the degree `n`, the projection to the summand,
followed by the inclusion, is the multiplication by `f_n`. -/
theorem summandπ_summandι (f : ℤ → R)
    (hf : ∀ n k, (scalarNatTrans (f n)).app (F k) = if k = n then 𝟙 _ else 0) :
    summandπ F F' n ≫ summandι F F' n = (scalarNatTrans (f n)).app ((zeroDiffTotal F F').X 0) := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  rw [← scalarNatTrans_naturality]
  refine ((HomologicalComplex.ι_mapBifunctorDesc_assoc (i₁ := p) (i₂ := q) (h := hpq) ..).trans
    ?_).trans (congrArg (· ≫ _) (scalarNatTrans_app_tensorObj_left (f n) (F p) (F' q))).symm
  rw [hf n p]
  by_cases hp : p = n
  · subst hp
    have hq : q = -p := by
      have h' : p + q = 0 := hpq
      lia
    subst hq
    rw [dite_eq_left rfl, ite_eq_left rfl, MonoidalCategory.id_whiskerRight]
    exact (Category.id_comp _).trans (Category.id_comp _).symm
  · rw [dite_eq_right hp, ite_eq_right hp, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
    exact Limits.zero_comp.symm

end Summand

section Summand

variable (F F' : ℤ → ModuleCat.{u} R) (n : ℤ) (f : ℤ → R)
  (hf : ∀ n k, (scalarNatTrans (f n)).app (F k) = if k = n then 𝟙 _ else 0)

include hf in
/-- The summand `Fⁿ ⊗ F'⁻ⁿ` is the image of `f_n` in the part of the tensor product in degree zero.
-/
def summandIsoSplitObj :
    F n ⊗ F' (-n) ≅ DCAG.Cohomology.InvertibleDerived.splitObj
      ((scalarNatTrans (f n)).app ((zeroDiffTotal F F').X 0)) where
  hom := kernel.lift _ (summandι F F' n) (by
    rw [Preadditive.comp_sub, Category.comp_id, ← summandπ_summandι F F' n f hf,
      ← Category.assoc, summandι_summandπ, Category.id_comp, sub_self])
  inv := DCAG.Cohomology.InvertibleDerived.splitι _ ≫ summandπ F F' n
  hom_inv_id := by
    rw [← Category.assoc, kernel.lift_ι, summandι_summandπ]
  inv_hom_id := by
    rw [← cancel_mono (DCAG.Cohomology.InvertibleDerived.splitι _), Category.assoc,
      kernel.lift_ι, Category.assoc, summandπ_summandι F F' n f hf, Category.id_comp]
    exact DCAG.Cohomology.InvertibleDerived.splitι_comp (by
      rw [← summandπ_summandι F F' n f hf, Category.assoc, ← Category.assoc (summandι F F' n),
        summandι_summandπ, Category.id_comp])

include hf in
/-- If the part of the tensor product in degree zero is `R`, then `Fⁿ ⊗ F'⁻ⁿ` is `f_n R`. -/
def tensorIsoSplitObjOfIso (Φ : (zeroDiffTotal F F').X 0 ≅ ModuleCat.of R R) :
    F n ⊗ F' (-n) ≅ DCAG.Cohomology.InvertibleDerived.splitObj
      ((scalarNatTrans (f n)).app (ModuleCat.of R R)) :=
  summandIsoSplitObj F F' n f hf ≪≫
    splitObjIsoOfIso Φ (scalarNatTrans_naturality (f n) Φ.hom).symm

end Summand

end DerivedCategory.Invertible
