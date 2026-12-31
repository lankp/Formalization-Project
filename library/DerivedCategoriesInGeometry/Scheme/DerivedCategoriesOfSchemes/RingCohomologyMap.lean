/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; names,
docstrings, proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.Independence

/-!
# The base change map on cohomology of a commutative square of rings

Let `R → A`, `R → R'`, `A → A'`, `R' → A'` be a commutative square of commutative rings, `K` an
object of `D(A)` and `K'` an object of `D(A')`.  The ring `A ⊗_R R'` acts on `H^n(K ⊗ᴸ_R R')`: `R'`
through its module structure, `A` through scalar multiplication on `K`.  A morphism
`φ : K ⊗ᴸ_A A' ⟶ K'` induces a unique `A'`-linear map

`A' ⊗_{A ⊗_R R'} H^n(K ⊗ᴸ_R R') ⟶ H^n(K')`

that sends `1 ⊗ m` to the image of `m` under the comparison map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'`
([Stacks, Tag 065Z]) followed by `φ`. For the stalks of a commutative square of schemes this is the
base change map of [Stacks, Tag 0DJ7].

## Main definitions

* `RingTheory.TorIndependence.baseChangeCohomologyOverBase`: the `R'`-module `H^n(K ⊗ᴸ_R R')`.
* `RingTheory.TorIndependence.baseChangeCohomologyAction`: the action of `A` on it.
* `RingTheory.TorIndependence.baseChangeCohomology`: the same group as a module over `A ⊗_R R'`.

## Main results

* `RingTheory.TorIndependence.existsUnique_module_baseChangeCohomologyOverBase`: the action of
  `A ⊗_R R'` is determined by those of `A` and `R'`.
* `RingTheory.TorIndependence.existsUnique_baseChangeCohomologyMap`: the base change map is
  determined by its values on the tensors `1 ⊗ m`.

## Implementation notes

The derived categories are taken in any model.  Extension of scalars has the new ring on the left of
the tensor product.

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open scoped ChangeOfRings

universe u w

namespace RingTheory.TorIndependence

/-! ### Scalar multiplication through derived functors -/

/-- If `F` carries `r • 𝟙 X` to `s • 𝟙 (F X)` for every `X`, then so does every left derived functor
of `F`. -/
private lemma map_smul_id_of_isLeftDerivedFunctor
    {R S C D H : Type*} [Ring R] [Ring S]
    [Category C] [Category D] [Category H]
    [Preadditive C] [Preadditive D] [Preadditive H]
    [Linear R C] [Linear R D] [Linear S H]
    (L : C ⥤ D) [L.Linear R] (W : MorphismProperty C) [L.IsLocalization W]
    (F : C ⥤ H) (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    [LF.IsLeftDerivedFunctor α W] (r : R) (s : S)
    (h : ∀ Z, F.map (r • 𝟙 Z) = s • 𝟙 (F.obj Z)) (Z : D) :
    LF.map (r • 𝟙 Z) = s • 𝟙 (LF.obj Z) := by
  have he : Functor.whiskerRight (Linear.toCatCenter R D r).asHom LF =
      (Functor.whiskerLeft LF (Linear.toCatCenter S H s).asHom : LF ⋙ 𝟭 H ⟶ LF ⋙ 𝟭 H) := by
    apply LF.leftDerived_ext α W LF
    ext W'
    change LF.map (r • 𝟙 (L.obj W')) ≫ α.app W' = (s • 𝟙 (LF.obj (L.obj W'))) ≫ α.app W'
    rw [← L.map_id, ← L.map_smul]
    change (L ⋙ LF).map (r • 𝟙 W') ≫ α.app W' = _
    rw [α.naturality, h]
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  exact congrArg (fun γ ↦ γ.app Z) he

/-- Extension of scalars along `f` carries multiplication by `r` to multiplication by `f r`. -/
private lemma extendScalars_map_smul_id {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars f).map (r • 𝟙 M) = f r • 𝟙 ((ModuleCat.extendScalars f).obj M) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  let := f.toAlgebra
  change (1 : S) ⊗ₜ[R] (r • m) = (f r * 1) ⊗ₜ[R] m
  rw [mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]

/-- Derived extension of scalars along `f` carries multiplication by `r` to multiplication by
`f r`. -/
theorem totalDerivedExtensionScalars_map_smul_id {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} S)]
    (f : R →+* S) (r : R) (K : DerivedCategory (ModuleCat.{u} R)) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor.map
      (r • 𝟙 K) = f r • 𝟙 _ := by
  let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f
  apply map_smul_id_of_isLeftDerivedFunctor DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) _ T.functor T.comparison
    r (f r) _ K
  intro P
  change DerivedCategory.Q.map
    (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map (r • 𝟙 P)) = _
  rw [show ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (r • 𝟙 P) = f r • 𝟙 _ from
        HomologicalComplex.hom_ext _ _ fun i ↦ extendScalars_map_smul_id f r (P.X i),
    Functor.map_smul, DerivedCategory.Q.map_id]
  rfl

/-- If an exact functor `F` between abelian categories carries multiplication by `r` to
multiplication by `s`, then so does the functor that it induces on derived categories. -/
private lemma mapDerivedCategory_map_smul_id
    {R S C D : Type*} [Ring R] [Ring S]
    [Category C] [Category D] [Abelian C] [Abelian D]
    [Linear R C] [Linear S D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (r : R) (s : S) (h : ∀ M, F.map (r • 𝟙 M) = s • 𝟙 (F.obj M))
    (K : DerivedCategory C) : F.mapDerivedCategory.map (r • 𝟙 K) = s • 𝟙 _ := by
  have he : Functor.whiskerRight (Linear.toCatCenter R (DerivedCategory C) r).asHom
        F.mapDerivedCategory =
      (Functor.whiskerLeft F.mapDerivedCategory (Linear.toCatCenter S (DerivedCategory D) s).asHom :
        F.mapDerivedCategory ⋙ 𝟭 _ ⟶ F.mapDerivedCategory ⋙ 𝟭 _) := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    intro P
    change F.mapDerivedCategory.map (r • 𝟙 (DerivedCategory.Q.obj P)) = s • 𝟙 _
    apply (cancel_mono (F.mapDerivedCategoryFactors.hom.app P)).mp
    rw [← DerivedCategory.Q.map_id, ← DerivedCategory.Q.map_smul]
    change (DerivedCategory.Q ⋙ F.mapDerivedCategory).map (r • 𝟙 P) ≫ _ = _
    rw [F.mapDerivedCategoryFactors.hom.naturality]
    change _ ≫ DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (r • 𝟙 P)) = _
    rw [show (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (r • 𝟙 P) = s • 𝟙 _ from
      HomologicalComplex.hom_ext _ _ fun i ↦ h (P.X i), Functor.map_smul, DerivedCategory.Q.map_id]
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  exact congrArg (fun γ ↦ γ.app K) he

/-! ### The module structure over the tensor product -/

/-- In `A ⊗_R S` a pure tensor is the product of its two factors. -/
private lemma tmul_eq_includeLeft_mul_includeRight
    {R A S : Type u} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (a : A) (s : S) :
    (a ⊗ₜ[R] s : A ⊗[R] S) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] S) *
        Algebra.TensorProduct.includeRight s := by
  change a ⊗ₜ[R] s = (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] s)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- An additive map from an `A ⊗_R S`-module to an `A'`-module that is semilinear on both factors is
semilinear over a ring map `k : A ⊗_R S → A'` with `k (a ⊗ s) = h a * i s`. -/
theorem map_tensorProduct_smul
    {R A S A' H H' : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing A']
    [Algebra R A] [Algebra R S] [AddCommGroup H] [Module (A ⊗[R] S) H]
    [AddCommGroup H'] [Module A' H'] (k : A ⊗[R] S →+* A') (h : A → A') (i : S → A')
    (hk : ∀ a s, k (a ⊗ₜ s) = h a * i s) (q : H →+ H')
    (hqa : ∀ (a : A) (m : H),
      q ((Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] S) • m) = h a • q m)
    (hqs : ∀ (s : S) (m : H),
      q ((Algebra.TensorProduct.includeRight s : A ⊗[R] S) • m) = i s • q m)
    (t : A ⊗[R] S) (m : H) : q (t • m) = k t • q m := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_smul, map_add, hx, hy, map_add, add_smul]
  | tmul a s =>
    have ht : (a ⊗ₜ[R] s : A ⊗[R] S) =
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] S) *
          Algebra.TensorProduct.includeRight s := by
      simp
    rw [hk, ht, mul_smul, hqa, hqs, mul_smul]

/-- The `A ⊗_R S`-module structure on an `S`-module `H` with an action `ρ` of `A` by `S`-linear
endomorphisms that agrees with the action of `S` on the elements of `R`. -/
abbrev moduleOfTensorProductAction
    {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (H : ModuleCat.{u} S) (ρ : A →+* Module.End S H)
    (hρ : ∀ r : R, ρ (algebraMap R A r) = algebraMap R S r • (1 : Module.End S H)) :
    Module (A ⊗[R] S) H :=
  letI : Module R H := Module.compHom H (algebraMap R S)
  letI : IsScalarTower R S H := IsScalarTower.of_compHom _ _ _
  letI : Module A H := Module.compHom H ρ
  letI : IsScalarTower R A H := ⟨fun r a m ↦ by
    change ρ (r • a) m = algebraMap R S r • ρ a m
    rw [Algebra.smul_def, map_mul, hρ]
    rfl⟩
  letI : SMulCommClass A S H := ⟨fun a r m ↦ (ρ a).map_smul r m⟩
  TensorProduct.Algebra.module

section TensorProductAction

variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S] (H : ModuleCat.{u} S) (ρ : A →+* Module.End S H)
  (hρ : ∀ r : R, ρ (algebraMap R A r) = algebraMap R S r • (1 : Module.End S H))

/-- The right factor acts through the given `S`-module structure. -/
theorem moduleOfTensorProductAction_includeRight_smul (s : S) (m : H) :
    letI := moduleOfTensorProductAction H ρ hρ
    (Algebra.TensorProduct.includeRight s : A ⊗[R] S) • m = s • m := by
  change ρ 1 (s • m) = s • m
  rw [map_one, Module.End.one_apply]

/-- The left factor acts through `ρ`. -/
theorem moduleOfTensorProductAction_includeLeft_smul (a : A) (m : H) :
    letI := moduleOfTensorProductAction H ρ hρ
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] S) • m = ρ a m := by
  change ρ a ((1 : S) • m) = ρ a m
  rw [one_smul]

include hρ in
/-- An `S`-module with an action of `A` that agrees with that of `S` on `R` has exactly one
`A ⊗_R S`-module structure that restricts to both. -/
private lemma existsUnique_module_tensorProduct :
    ∃! M : Module (A ⊗[R] S) H,
      letI := M
      (∀ (r : S) (m : H), (Algebra.TensorProduct.includeRight r : A ⊗[R] S) • m = r • m) ∧
      (∀ (a : A) (m : H),
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] S) • m = ρ a m) := by
  let M := moduleOfTensorProductAction H ρ hρ
  have hr := moduleOfTensorProductAction_includeRight_smul H ρ hρ
  have hl := moduleOfTensorProductAction_includeLeft_smul H ρ hρ
  refine ⟨M, ⟨hr, hl⟩, fun M' hM' ↦ Module.ext' M' M fun t m ↦ ?_⟩
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (M'.add_smul x y m).trans
      ((congrArg₂ (· + ·) hx hy).trans (M.add_smul x y m).symm)
  | tmul a b =>
    have h' : (letI := M'; (a ⊗ₜ[R] b) • m) = ρ a (b • m) := by
      let := M'
      rw [tmul_eq_includeLeft_mul_includeRight a b, mul_smul, hM'.1, hM'.2]
    exact h'

end TensorProductAction

/-! ### Cohomology of the derived base change -/

section Cohomology

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R']
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} R')]

/-- The `R'`-module `H^n(K ⊗ᴸ_R R')`, for `K` in `D(A)` with scalars restricted to `R`. -/
abbrev baseChangeCohomologyOverBase (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    ModuleCat.{u} R' :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).obj
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')).functor.obj
        ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.obj K))

/-- The action of `A` on `H^n(K ⊗ᴸ_R R')`: an element `a` acts through multiplication by `a` on
`K`. -/
def baseChangeCohomologyAction (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    A →+* Module.End R' (baseChangeCohomologyOverBase (R := R) (R' := R') K n) :=
  let G := (ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory ⋙
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')).functor ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} R') n
  { toFun := fun a ↦ (G.map (a • (𝟙 K))).hom
    map_one' := congrArg ModuleCat.Hom.hom
      ((congrArg G.map (one_smul A (𝟙 K))).trans (G.map_id K))
    map_mul' := fun a b ↦ by
      have hab : (a * b) • (𝟙 K) = (b • (𝟙 K)) ≫ (a • (𝟙 K)) := by
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      exact congrArg ModuleCat.Hom.hom ((congrArg G.map hab).trans (G.map_comp _ _))
    map_zero' := congrArg ModuleCat.Hom.hom
      ((congrArg G.map (zero_smul A (𝟙 K))).trans (G.map_zero K K))
    map_add' := fun a b ↦ congrArg ModuleCat.Hom.hom
      ((congrArg G.map (add_smul a b (𝟙 K))).trans G.map_add) }

/-- The value of the action of `A` on `H^n(K ⊗ᴸ_R R')`. -/
theorem baseChangeCohomologyAction_apply (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ)
    (a : A) (m : baseChangeCohomologyOverBase (R := R) (R' := R') K n) :
    let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')
    baseChangeCohomologyAction (R := R) (R' := R') K n a m =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
        (T.functor.map ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map
          (a • (𝟙 K))))).hom m :=
  rfl

/-- An element of `R` acts on `H^n(K ⊗ᴸ_R R')` through `A` as through `R'`. -/
theorem baseChangeCohomologyAction_algebraMap (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ)
    (r : R) :
    baseChangeCohomologyAction (R := R) (R' := R') K n (algebraMap R A r) =
      algebraMap R R' r •
        (1 : Module.End R' (baseChangeCohomologyOverBase (R := R) (R' := R') K n)) := by
  have hres := mapDerivedCategory_map_smul_id (ModuleCat.restrictScalars (algebraMap R A))
    (algebraMap R A r) r (fun M ↦ by ext m; rfl) K
  let := DerivedCategory.homologyFunctor_linear (C := ModuleCat.{u} R') R' n
  change ((DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')).functor.map
        ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map
          (algebraMap R A r • 𝟙 K)))).hom = _
  rw [hres, totalDerivedExtensionScalars_map_smul_id, Functor.map_smul,
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map_id]
  rfl

/-- **The action of `A ⊗_R R'` on `H^n(K ⊗ᴸ_R R')`** is the unique one that restricts to the
`R'`-module structure and to the action of `A` through scalar multiplication on `K`. -/
theorem existsUnique_module_baseChangeCohomologyOverBase
    (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    let H := baseChangeCohomologyOverBase (R := R) (R' := R') K n
    let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')
    ∃! M : Module (A ⊗[R] R') H,
      letI := M
      (∀ (r : R') (m : H), (Algebra.TensorProduct.includeRight r : A ⊗[R] R') • m = r • m) ∧
      (∀ (a : A) (m : H),
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] R') • m =
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
            (T.functor.map ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map
              (a • (𝟙 K))))).hom m) :=
  existsUnique_module_tensorProduct _ (baseChangeCohomologyAction K n)
    (baseChangeCohomologyAction_algebraMap K n)

/-- **The `A ⊗_R R'`-module `H^n(K ⊗ᴸ_R R')`**, with the same underlying group as the
`R'`-module. -/
def baseChangeCohomology (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    ModuleCat.{u} (A ⊗[R] R') :=
  letI := Classical.choose
    (existsUnique_module_baseChangeCohomologyOverBase (R := R) (R' := R') K n).exists
  ModuleCat.of (A ⊗[R] R') (baseChangeCohomologyOverBase (R := R) (R' := R') K n)

/-- The right factor of `A ⊗_R R'` acts on `H^n(K ⊗ᴸ_R R')` through the `R'`-module structure. -/
theorem baseChangeCohomology_includeRight_smul (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ)
    (r : R') (m : baseChangeCohomology (R := R) (R' := R') K n) :
    (Algebra.TensorProduct.includeRight r : A ⊗[R] R') • m =
      r • (show baseChangeCohomologyOverBase (R := R) (R' := R') K n from m) := by
  let P := existsUnique_module_baseChangeCohomologyOverBase (R := R) (R' := R') K n
  let := Classical.choose P.exists
  exact (Classical.choose_spec P.exists).1 r m

/-- The left factor of `A ⊗_R R'` acts on `H^n(K ⊗ᴸ_R R')` through scalar multiplication on `K`. -/
theorem baseChangeCohomology_includeLeft_smul (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ)
    (a : A) (m : baseChangeCohomology (R := R) (R' := R') K n) :
    let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] R') • m =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
        (T.functor.map ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map
          (a • (𝟙 K))))).hom m := by
  let P := existsUnique_module_baseChangeCohomologyOverBase (R := R) (R' := R') K n
  let := Classical.choose P.exists
  exact (Classical.choose_spec P.exists).2 a m

end Cohomology

/-! ### The base change map on cohomology -/

/-- The map `H^n(F K) ⟶ H^n(K')` of `R'`-modules induced by a natural transformation
`τ : F ⟶ (- ⊗ᴸ_A A')` over `R'` and a morphism `φ : K ⊗ᴸ_A A' ⟶ K'` carries multiplication by `a`
on `K` to multiplication by the image of `a` in `A'`. -/
theorem homologyFunctor_map_smul_id_comp
    {A R' A' : Type u} [CommRing A] [CommRing R'] [CommRing A'] (h : A →+* A') (i : R' →+* A')
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w} (ModuleCat.{u} R')]
    [HasDerivedCategory.{w} (ModuleCat.{u} A')]
    (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} R'))
    (τ : F ⟶ (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      h).functor ⋙ (ModuleCat.restrictScalars i).mapDerivedCategory)
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      h).functor.obj K ⟶ K') (n : ℤ) (a : A) :
    let q := (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
        (τ.app K ≫ (ModuleCat.restrictScalars i).mapDerivedCategory.map φ) ≫
      ((ModuleCat.restrictScalars i).mapDerivedCategoryHomologyIso n).hom.app K'
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map (F.map (a • 𝟙 K)) ≫ q =
      q ≫ (ModuleCat.restrictScalars i).map
        (h a • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K')) := by
  let Th := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h
  let C := (ModuleCat.restrictScalars i).mapDerivedCategory
  let J := DerivedCategory.homologyFunctor (ModuleCat.{u} R') n
  let e := (ModuleCat.restrictScalars i).mapDerivedCategoryHomologyIso n
  let := DerivedCategory.homologyFunctor_linear (C := ModuleCat.{u} A') A' n
  intro q
  have hφ : Th.functor.map (a • 𝟙 K) ≫ φ = φ ≫ (h a • 𝟙 K') := by
    rw [totalDerivedExtensionScalars_map_smul_id]
    change (h a • 𝟙 (Th.functor.obj K)) ≫ φ = φ ≫ (h a • 𝟙 K')
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have hd : F.map (a • 𝟙 K) ≫ τ.app K ≫ C.map φ =
      (τ.app K ≫ C.map φ) ≫ C.map (h a • 𝟙 K') := by
    rw [← Category.assoc, τ.naturality]
    change (τ.app K ≫ C.map (Th.functor.map (a • 𝟙 K))) ≫ C.map φ = _
    rw [Category.assoc, ← C.map_comp, hφ, C.map_comp, Category.assoc]
  have hn := e.hom.naturality (h a • 𝟙 K')
  dsimp only [q]
  rw [← Category.assoc, ← J.map_comp, hd, J.map_comp, Category.assoc]
  change _ ≫ ((C ⋙ J).map (h a • 𝟙 K') ≫ e.hom.app K') = _
  rw [hn]
  dsimp only [Functor.comp_map]
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  exact (Category.assoc _ _ _).symm

/-- The map `S ⊗_R M ⟶ N` adjoint to `l : M ⟶ N` sends `1 ⊗ m` to `l m`. -/
theorem extendRestrictScalarsAdj_homEquiv_symm_one_tmul {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (l : M ⟶ (ModuleCat.restrictScalars f).obj N) (m : M) :
    (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm l).hom ((1 : S) ⊗ₜ[R, f] m) =
      l.hom m :=
  congrArg (fun z ↦ z.hom m)
    (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).apply_symm_apply l)

/-- **The base change map on cohomology** ([Stacks, Tag 0DJ7] for rings).  For a commutative square
of commutative rings and a morphism `φ : K ⊗ᴸ_A A' ⟶ K'` there is exactly one `A'`-linear map

`A' ⊗_{A ⊗_R R'} H^n(K ⊗ᴸ_R R') ⟶ H^n(K')`

that sends `1 ⊗ m` to the image of `m` under the comparison map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` followed by
`φ`. -/
theorem existsUnique_baseChangeCohomologyMap
    {R A R' A' : Type u}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [Algebra R A] [Algebra R R'] [Algebra R A']
    [Algebra A A'] [Algebra R' A']
    [IsScalarTower R A A'] [IsScalarTower R R' A']
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R')] [HasDerivedCategory.{w} (ModuleCat.{u} A')]
    (K : DerivedCategory (ModuleCat.{u} A))
    (K' : DerivedCategory (ModuleCat.{u} A'))
    (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).functor.obj K ⟶ K')
    (n : ℤ) :
    let f : R →+* A := algebraMap R A
    let g : R →+* R' := algebraMap R R'
    let h : A →+* A' := algebraMap A A'
    let i : R' →+* A' := algebraMap R' A'
    let sq : h.comp f = i.comp g :=
      (IsScalarTower.algebraMap_eq R A A').symm.trans (IsScalarTower.algebraMap_eq R R' A')
    let B := A ⊗[R] R'
    let k : B →+* A' :=
      (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R A A')
        (IsScalarTower.toAlgHom R R' A') (fun _ _ ↦ Commute.all _ _)).toRingHom
    let Tg := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g
    let Th := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h
    have _ := Tg.isLeftDerived
    have _ := Th.isLeftDerived
    let τ := (@derivedBaseChangeComparison.{u, u, u, u, u, w, w, w, w}
      R A R' A' _ _ _ _ _ _ _ _ f g h i sq
      Tg.functor Th.functor Tg.comparison Th.comparison
      Tg.isLeftDerived Th.isLeftDerived).2.1
    let H := baseChangeCohomology (R := R) (R' := R') K n
    let H' := (DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K'
    let e' := ((ModuleCat.restrictScalars i).mapDerivedCategoryHomologyIso n).app K'
    ∃! b : (ModuleCat.extendScalars k).obj H ⟶ H',
      ∀ m : H,
        b.hom ((1 : A') ⊗ₜ[B, k] m) =
          e'.hom.hom (((DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
            (τ.app K ≫ (ModuleCat.restrictScalars i).mapDerivedCategory.map φ)).hom m) := by
  intro f g h i sq B k Tg Th _ _ τ H H' e'
  let q := (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
    (τ.app K ≫ (ModuleCat.restrictScalars i).mapDerivedCategory.map φ) ≫ e'.hom
  have hqa (a : A) (m : H) :
      q.hom ((Algebra.TensorProduct.includeLeft (R := R) (S := R) a : B) • m) =
        h a • (show H' from q.hom m) := by
    rw [baseChangeCohomology_includeLeft_smul]
    exact congrArg (fun l ↦ l.hom m) (homologyFunctor_map_smul_id_comp h i _ τ K K' φ n a)
  have hqr (r : R') (m : H) :
      q.hom ((Algebra.TensorProduct.includeRight r : B) • m) = i r • (show H' from q.hom m) := by
    rw [baseChangeCohomology_includeRight_smul]
    exact q.hom.map_smul r m
  let l : H ⟶ (ModuleCat.restrictScalars k).obj H' :=
    ModuleCat.ofHom (X := H) (Y := (ModuleCat.restrictScalars k).obj H')
      (show H →ₗ[B] ((ModuleCat.restrictScalars k).obj H') from
        { toFun := fun m ↦ q.hom m
          map_add' := fun x y ↦ q.hom.map_add x y
          map_smul' := map_tensorProduct_smul (H := H) (H' := H') k h i (fun _ _ ↦ rfl)
            q.hom.toAddMonoidHom hqa hqr })
  have hb := extendRestrictScalarsAdj_homEquiv_symm_one_tmul k l
  exact ⟨_, hb, fun b' hb' ↦ ModuleCat.ExtendScalars.hom_ext fun m ↦ (hb' m).trans (hb m).symm⟩

end RingTheory.TorIndependence

end
