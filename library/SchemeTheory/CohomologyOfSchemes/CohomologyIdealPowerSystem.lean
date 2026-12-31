/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyIdealPowerSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.Filtration.IdealPowerSystemNoetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule

/-!
# The cohomology of the powers of an ideal

Let `A` be a ring, `I ⊆ A` an ideal, `X` a scheme over `Spec A`, and `ℱ` a module on `X`.

## Main definitions

* `DCAG.Cohomology.FormalFunctions.idealPowerSmul`: the multiplication `Iⁿℱ ⟶ Iᵐℱ` by an element of
  `Iᵏ`, for `m ≤ k + n`.
* `DCAG.Cohomology.FormalFunctions.cohomologyIdealPowerSystem`: the groups `Hᵖ(X, Iⁿℱ)` with their
  homomorphisms to `Hᵖ(X, ℱ)` and the multiplications by the powers of `I`.

## Main results

* `DCAG.Cohomology.FormalFunctions.exists_uniform_bound_cohomology`: if `⨁ₙ Hᵖ(X, Iⁿℱ)` is finite
  over the Rees algebra, there is a bound `c` such that the image of `Hᵖ(X, Iʳℱ)` is in `Iʳ⁻ᶜ Hᵖ(X,
  ℱ)` and the kernels are those of the maps to `Hᵖ(X, Iᵐℱ)`.

## References

* [Stacks Project, Tag 02OA](https://stacks.math.columbia.edu/tag/02OA)
* [Stacks Project, Tag 02O8](https://stacks.math.columbia.edu/tag/02O8)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower DCAG.Cohomology.AffineBase
open scoped ModuleCat.Algebra

universe u

namespace DCAG.Cohomology.FormalFunctions

attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))
  (F : X.left.Modules)

/-! ### The filtration and multiplication by a function on the base -/

/-- The submodule `Iⁿℱ` of `ℱ`. -/
abbrev idealPowerSub (n : ℕ) : F.Submodule :=
  idealPowerMultiple (baseIdealSheaf A I X.hom) n F

/-- For `m ≤ k + n`, the product of an element of `Iᵏ` and a section of `Iⁿℱ` is a section of `Iᵐℱ`.
-/
private theorem smul_mem_idealPowerSub_obj {k n m : ℕ} (hm : m ≤ k + n) {a : A} (ha : a ∈ I ^ k)
    (U : X.left.affineOpens) {x : Γ(F, U.1)}
    (hx : x ∈ ((baseIdealSheaf A I X.hom).ideal U) ^ n •
      (⊤ : Submodule Γ(X.left, U.1) Γ(F, U.1))) :
    (show Γ(X.left, U.1) from baseRingToSections A X (op U.1) a) • x ∈
      (idealPowerSub I X F m).toSubmodule.obj (op U.1) := by
  have haU : (show Γ(X.left, U.1) from baseRingToSections A X (op U.1) a) ∈
      ((baseIdealSheaf A I X.hom).ideal U) ^ k := by
    rw [baseIdealSheaf_ideal, ← Ideal.map_pow, ← baseIdeal_pow]
    exact Ideal.mem_map_of_mem _ (mem_baseIdeal A (I ^ k) X.hom ha)
  exact le_idealPowerMultiple_obj (baseIdealSheaf A I X.hom) m F U
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right hm)
      (by rw [pow_add, mul_smul]; exact Submodule.smul_mem_smul haU hx))

/-- For `m ≤ k + n`, the multiplication by an element of `Iᵏ` maps `Iⁿℱ` into `Iᵐℱ`. -/
theorem idealPowerSub_le_comap_smul {k n m : ℕ} (hm : m ≤ k + n) {a : A} (ha : a ∈ I ^ k) :
    idealPowerSub I X F n ≤ sheafSubmoduleComap (a • 𝟙 F) (idealPowerSub I X F m) := by
  rw [idealPowerMultiple_le_iff]
  intro U x hx
  exact smul_mem_idealPowerSub_obj I X F hm ha U hx

/-- For `m ≤ k`, the multiplication by an element of `Iᵏ` maps `ℱ` into `Iᵐℱ`. -/
theorem top_le_comap_smul {k m : ℕ} (hm : m ≤ k) {a : A} (ha : a ∈ I ^ k) :
    (⊤ : F.Submodule) ≤ sheafSubmoduleComap (a • 𝟙 F) (idealPowerSub I X F m) := by
  refine ge_of_eq (sheafSubmodule_eq_top_of_affine _ fun U x _ ↦ ?_)
  exact smul_mem_idealPowerSub_obj (n := 0) I X F hm ha U
    (by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top)

/-- The module `Iⁿℱ` on `X`; reducible, for its homomorphism to `ℱ`. -/
abbrev idealPowerMod (n : ℕ) : X.left.Modules := (idealPowerSub I X F n).toSheafOfModules

/-- For `m ≤ k + n`, the multiplication `Iⁿℱ ⟶ Iᵐℱ` by an element of `Iᵏ`. -/
def idealPowerSmul {k n m : ℕ} (hm : m ≤ k + n) (a : A) (ha : a ∈ I ^ k) :
    idealPowerMod I X F n ⟶ idealPowerMod I X F m :=
  sheafSubmoduleMap (a • 𝟙 F) _ _ (idealPowerSub_le_comap_smul I X F hm ha)

/-- For `m ≤ k`, the product of an element of `Iᵏ` and a section of `ℱ` is a section of `Iᵐℱ`. -/
theorem smul_mem_idealPowerSub {k m : ℕ} (hm : m ≤ k) (a : A) (ha : a ∈ I ^ k)
    (U : (Opens X.left)ᵒᵖ) (x : F.val.obj U) :
    ((a • 𝟙 F).val.app U).hom x ∈ (idealPowerSub I X F m).toSubmodule.obj U :=
  top_le_comap_smul I X F hm ha U (by rw [sheafTop_obj]; exact Submodule.mem_top)

/-- For `m ≤ k`, the multiplication `ℱ ⟶ Iᵐℱ` by an element of `Iᵏ`. -/
def idealPowerSmulTop {k m : ℕ} (hm : m ≤ k) (a : A) (ha : a ∈ I ^ k) :
    F ⟶ idealPowerMod I X F m :=
  ⟨{ app U := ModuleCat.ofHom
        { toFun x := ⟨((a • 𝟙 F).val.app U).hom x, smul_mem_idealPowerSub I X F hm a ha U x⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
          map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x) }
     naturality := by
       intro U V g
       apply ModuleCat.Hom.ext
       ext x
       exact Subtype.ext (PresheafOfModules.naturality_apply (a • 𝟙 F).val g x) }⟩

/-- Two homomorphisms of modules on `X` with the same values on sections are equal. -/
theorem hom_ext_of_sections {M N : X.left.Modules} {f g : M ⟶ N}
    (h : ∀ (U : (Opens X.left)ᵒᵖ) (x : M.val.obj U),
      (f.val.app U).hom x = (g.val.app U).hom x) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.Hom.ext
  funext U
  apply ModuleCat.Hom.ext
  ext x
  exact h U x

/-- The composite of the multiplication by `a` with the inclusion in `ℱ` is the inclusion followed
by `a • 𝟙`. -/
@[simp]
theorem idealPowerSmul_comp_ι {k n m : ℕ} (hm : m ≤ k + n) (a : A) (ha : a ∈ I ^ k) :
    idealPowerSmul I X F hm a ha ≫ (idealPowerSub I X F m).ι =
      (idealPowerSub I X F n).ι ≫ (a • 𝟙 F) :=
  sheafSubmoduleMap_comp_ι _ _ _ _

/-- Equal homomorphisms of modules on `X` have the same values on sections. -/
theorem apply_congr {M N : X.left.Modules} {f g : M ⟶ N} (h : f = g)
    (U : (Opens X.left)ᵒᵖ) (y : M.val.obj U) :
    (f.val.app U).hom y = (g.val.app U).hom y :=
  congrArg (fun φ : M ⟶ N ↦ (φ.val.app U).hom y) h

/-! ### The identities between the multiplication maps -/

/-- The multiplication by `b` followed by that by `a` on `ℱ` is the multiplication by `a * b`. -/
theorem smul_id_comp_smul_id (a b : A) :
    (b • 𝟙 F) ≫ (a • 𝟙 F) = (a * b) • 𝟙 F := by
  rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

/-- The inclusion of `Iⁿℱ` in itself is the identity. -/
@[simp]
theorem idealPowerMultipleMap_refl (n : ℕ) :
    idealPowerMultipleMap (baseIdealSheaf A I X.hom) F (le_refl n) = 𝟙 _ :=
  cancel_sheafSubmodule_ι _ _ _ (hom_ext_of_sections X fun _ _ ↦ rfl)

/-- The multiplication `Iⁿℱ ⟶ Iⁿℱ` by `a` is `a • 𝟙`. -/
theorem idealPowerSmul_self {k n : ℕ} (hm : n ≤ k + n) (a : A) (ha : a ∈ I ^ k) :
    idealPowerSmul I X F hm a ha = a • 𝟙 (idealPowerMod I X F n) :=
  cancel_sheafSubmodule_ι _ _ _ (hom_ext_of_sections X fun _ _ ↦ rfl)

/-- The multiplication by `a ∈ Iᵏ` from `Iⁿℱ`, followed by the inclusion in `Iᵏℱ`, is the inclusion
of `Iⁿℱ` in `ℱ` followed by the multiplication `ℱ ⟶ Iᵏℱ`. -/
theorem idealPowerSmul_comp_idealPowerMultipleMap_eq {k n : ℕ} (a : A) (ha : a ∈ I ^ k) :
    idealPowerSmul I X F (le_refl (k + n)) a ha ≫
        idealPowerMultipleMap (baseIdealSheaf A I X.hom) F (Nat.le_add_right k n) =
      (idealPowerSub I X F n).ι ≫ idealPowerSmulTop I X F (le_refl k) a ha :=
  cancel_sheafSubmodule_ι _ _ _ (hom_ext_of_sections X fun _ _ ↦ rfl)

/-- The composite of two multiplications is the multiplication by the product. -/
theorem idealPowerSmul_comp_idealPowerSmul {k l n q m : ℕ} (hq : q ≤ l + n) (hm : m ≤ k + q)
    (hm' : m ≤ k + l + n) (a b : A) (ha : a ∈ I ^ k) (hb : b ∈ I ^ l) :
    idealPowerSmul I X F hq b hb ≫ idealPowerSmul I X F hm a ha =
      idealPowerSmul I X F hm' (a * b) (by rw [pow_add]; exact Ideal.mul_mem_mul ha hb) :=
  cancel_sheafSubmodule_ι _ _ _ (hom_ext_of_sections X fun U x ↦
    apply_congr X (smul_id_comp_smul_id X F a b) U x.1)

/-- The multiplication by a sum is the sum of the multiplications. -/
theorem idealPowerSmul_add {k n m : ℕ} (hm : m ≤ k + n) (a a' : A) (ha : a ∈ I ^ k)
    (ha' : a' ∈ I ^ k) :
    idealPowerSmul I X F hm (a + a') (Ideal.add_mem _ ha ha') =
      idealPowerSmul I X F hm a ha + idealPowerSmul I X F hm a' ha' :=
  cancel_sheafSubmodule_ι _ _ _ (hom_ext_of_sections X fun U x ↦
    apply_congr X (add_smul a a' (𝟙 F)) U x.1)

/-- The multiplication by `c * a` is `c` times the multiplication by `a`. -/
theorem idealPowerSmul_smul {k n m : ℕ} (hm : m ≤ k + n) (r a : A) (ha : a ∈ I ^ k) :
    idealPowerSmul I X F hm (r * a) (Ideal.mul_mem_left _ r ha) =
      r • idealPowerSmul I X F hm a ha :=
  cancel_sheafSubmodule_ι _ _ _ (hom_ext_of_sections X fun U x ↦
    apply_congr X
      (((smul_id_comp_smul_id X F a r).trans
        (congrArg (fun c : A ↦ c • 𝟙 F) (mul_comm a r))).symm) U x.1)

/-! ### The cohomology of the filtration as a Rees system -/

variable (p : ℕ)

/-- The functor `Hᵖ(X, -)` to the modules over the global functions; reducible, for its structure as
an additive functor. -/
abbrev cohomologyFunctor : X.left.Modules ⥤ ModuleCat.{u} Γ(X.left, ⊤) :=
  (moduleGlobalSections X.left).rightDerived p

/-- The functor `Hᵖ(X, -)` is `A`-linear. -/
instance cohomologyFunctor_linear : (cohomologyFunctor X p).Linear A :=
  linear_rightDerived_moduleGlobalSections A X p

/-- The `A`-module `Hᵖ(X, ℱ)`; reducible, for the module structure. -/
abbrev cohomology : Type u := (cohomologyFunctor X p).obj F

/-- The `A`-module `Hᵖ(X, Iⁿℱ)`; reducible, for the module structure. -/
abbrev cohomologyIdealPower (n : ℕ) : Type u :=
  (cohomologyFunctor X p).obj (idealPowerMod I X F n)

/-- The functor `Hᵖ(X, -)` is compatible with composition, on elements. -/
theorem cohomologyFunctor_map_comp_apply {M N P : X.left.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (x : (cohomologyFunctor X p).obj M) :
    ((cohomologyFunctor X p).map g).hom (((cohomologyFunctor X p).map f).hom x) =
      ((cohomologyFunctor X p).map (f ≫ g)).hom x :=
  (congrArg (fun φ : (cohomologyFunctor X p).obj M ⟶ (cohomologyFunctor X p).obj P ↦ φ.hom x)
    ((cohomologyFunctor X p).map_comp f g)).symm

/-- The functor `Hᵖ(X, -)` maps the identity to the identity, on elements. -/
theorem cohomologyFunctor_map_id_apply {M : X.left.Modules}
    (y : (cohomologyFunctor X p).obj M) :
    ((cohomologyFunctor X p).map (𝟙 M)).hom y = y := by
  exact congrArg (fun φ : (cohomologyFunctor X p).obj M ⟶ (cohomologyFunctor X p).obj M ↦ φ.hom y)
    (CategoryTheory.Functor.map_id _ M)

/-- The functor `Hᵖ(X, -)` maps the multiplication by `a` to the multiplication by `a`, on elements.
-/
theorem cohomologyFunctor_map_smul_id_apply (a : A) {M : X.left.Modules}
    (y : (cohomologyFunctor X p).obj M) :
    ((cohomologyFunctor X p).map (a • 𝟙 M)).hom y = a • y := by
  rw [Functor.map_smul]
  exact congrArg (a • ·) (cohomologyFunctor_map_id_apply X p y)

/-- For `m ≤ n`, the homomorphism `Hᵖ(X, Iⁿℱ) ⟶ Hᵖ(X, Iᵐℱ)`. -/
def cohomologyTr {m n : ℕ} (h : m ≤ n) :
    cohomologyIdealPower I X F p n →ₗ[A] cohomologyIdealPower I X F p m :=
  (((cohomologyFunctor X p).map
    (idealPowerMultipleMap (baseIdealSheaf A I X.hom) F h)).hom).restrictScalars A

/-- The homomorphism `Hᵖ(X, Iⁿℱ) ⟶ Hᵖ(X, ℱ)`. -/
def cohomologyProj (n : ℕ) :
    cohomologyIdealPower I X F p n →ₗ[A] cohomology X F p :=
  (((cohomologyFunctor X p).map (idealPowerSub I X F n).ι).hom).restrictScalars A

/-- An element of the `n`-th power of the image of `I` under the identity is in `Iⁿ`. -/
theorem mem_pow_of_mem_map_id {k : ℕ} {a : A} (ha : a ∈ (I.map (RingHom.id A)) ^ k) :
    a ∈ I ^ k := by
  rwa [Ideal.map_id] at ha

/-- The multiplication `Iᵏ → Hom(Hᵖ(X, Iⁿℱ), Hᵖ(X, Iᵏ⁺ⁿℱ))`. -/
def cohomologyMul (k n : ℕ) :
    ↥((I.map (RingHom.id A)) ^ k) →ₗ[A]
      cohomologyIdealPower I X F p n →ₗ[A] cohomologyIdealPower I X F p (k + n) where
  toFun a := (((cohomologyFunctor X p).map (idealPowerSmul I X F (le_refl (k + n)) (a : A)
    (mem_pow_of_mem_map_id I a.2))).hom).restrictScalars A
  map_add' a a' := by
    refine LinearMap.ext fun x ↦ ?_
    change ((cohomologyFunctor X p).map (idealPowerSmul I X F (le_refl (k + n))
      ((a : A) + (a' : A)) _)).hom x = _
    rw [idealPowerSmul_add I X F (le_refl (k + n)) (a : A) (a' : A)
        (mem_pow_of_mem_map_id I a.2) (mem_pow_of_mem_map_id I a'.2),
      Functor.map_add]
    rfl
  map_smul' r a := by
    refine LinearMap.ext fun x ↦ ?_
    change ((cohomologyFunctor X p).map (idealPowerSmul I X F (le_refl (k + n))
      (r * (a : A)) _)).hom x = _
    rw [idealPowerSmul_smul I X F (le_refl (k + n)) r (a : A) (mem_pow_of_mem_map_id I a.2),
      Functor.map_smul]
    rfl

/-- Two multiplications by equal elements with equal degrees of the target have equal values in `Σ
n, Hᵖ(X, Iⁿℱ)`. -/
theorem sigma_cohomologyMul_congr {k n m m' : ℕ} (e : m = m') (hm : m ≤ k + n) (hm' : m' ≤ k + n)
    (a : A) (ha : a ∈ I ^ k) (x : cohomologyIdealPower I X F p n) :
    (⟨m, ((cohomologyFunctor X p).map (idealPowerSmul I X F hm a ha)).hom x⟩ :
        Σ j, cohomologyIdealPower I X F p j) =
      ⟨m', ((cohomologyFunctor X p).map (idealPowerSmul I X F hm' a ha)).hom x⟩ := by
  subst e; rfl

/-- The multiplications by `b ∈ Iˡ` and `a ∈ Iᵏ` on `Σ n, Hᵖ(X, Iⁿℱ)` compose to that by `a * b`. -/
theorem sigma_cohomologyMul_mul {k l n : ℕ} {a b c : A} (ha : a ∈ I ^ k) (hb : b ∈ I ^ l)
    (hc : c ∈ I ^ (k + l)) (h : c = a * b) (x : cohomologyIdealPower I X F p n) :
    (⟨k + l + n, ((cohomologyFunctor X p).map
        (idealPowerSmul I X F (le_refl (k + l + n)) c hc)).hom x⟩ :
        Σ j, cohomologyIdealPower I X F p j) =
      ⟨k + (l + n), ((cohomologyFunctor X p).map
        (idealPowerSmul I X F (le_refl (k + (l + n))) a ha)).hom
          (((cohomologyFunctor X p).map
            (idealPowerSmul I X F (le_refl (l + n)) b hb)).hom x)⟩ := by
  subst h
  have hle : k + (l + n) ≤ k + l + n := (Nat.add_assoc k l n).ge
  rw [sigma_cohomologyMul_congr I X F p (Nat.add_assoc k l n) le_rfl hle (a * b) hc x,
    cohomologyFunctor_map_comp_apply, idealPowerSmul_comp_idealPowerSmul I X F
      (le_refl (l + n)) (le_refl (k + (l + n))) hle a b ha hb]

/-- The system of the groups `Hᵖ(X, Iⁿℱ)` over `Hᵖ(X, ℱ)` with the multiplications by the powers of
`I`. -/
def cohomologyIdealPowers :
    DCAG.RingTheory.IdealPowerSystem (I.map (RingHom.id A)) (cohomologyIdealPower I X F p)
      (cohomology X F p) where
  tr := fun {_ _} h ↦ cohomologyTr I X F p h
  tr_tr h₁ h₂ x :=
    (cohomologyFunctor_map_comp_apply X p _ _ x).trans
      (congrArg (fun φ : _ ⟶ _ ↦ ((cohomologyFunctor X p).map φ).hom x)
        (idealPowerMultipleMap_comp (baseIdealSheaf A I X.hom) F h₁ h₂))
  proj n := cohomologyProj I X F p n
  proj_tr h x :=
    (cohomologyFunctor_map_comp_apply X p _ _ x).trans
      (congrArg (fun φ : _ ⟶ _ ↦ ((cohomologyFunctor X p).map φ).hom x)
        (idealPowerMultipleMap_comp_ι (baseIdealSheaf A I X.hom) F h))
  mul k n := cohomologyMul I X F p k n
  proj_mul k n a x :=
    (cohomologyFunctor_map_comp_apply X p _ _ x).trans
      ((congrArg (fun φ : _ ⟶ _ ↦ ((cohomologyFunctor X p).map φ).hom x)
        (idealPowerSmul_comp_ι I X F (le_refl (k + n)) (a : A)
          (mem_pow_of_mem_map_id I a.2))).trans
        ((cohomologyFunctor_map_comp_apply X p _ _ x).symm.trans
          (cohomologyFunctor_map_smul_id_apply X p (a : A) _)))
  tr_mul_of_proj_eq_zero k _ a x hx :=
    (cohomologyFunctor_map_comp_apply X p _ _ x).trans
      ((congrArg (fun φ : _ ⟶ _ ↦ ((cohomologyFunctor X p).map φ).hom x)
        (idealPowerSmul_comp_idealPowerMultipleMap_eq I X F (a : A)
          (mem_pow_of_mem_map_id I a.2))).trans
        ((cohomologyFunctor_map_comp_apply X p _ _ x).symm.trans
          ((congrArg (fun y ↦ ((cohomologyFunctor X p).map
            (idealPowerSmulTop I X F (le_refl k) (a : A)
              (mem_pow_of_mem_map_id I a.2))).hom y) hx).trans (map_zero _))))

/-- The system `cohomologyIdealPowers` is a system over the Rees algebra of `I`: the multiplications
are associative. -/
def cohomologyIdealPowerSystem :
    DCAG.RingTheory.ReesSystem (RingHom.id A) I (cohomologyIdealPower I X F p)
      (cohomology X F p) where
  toIdealPowerSystem := cohomologyIdealPowers I X F p
  tr_of_eq := fun {_ _} h e x ↦ by
    subst e
    exact congrArg (Sigma.mk _)
      ((congrArg (fun φ : _ ⟶ _ ↦ ((cohomologyFunctor X p).map φ).hom x)
        (idealPowerMultipleMap_refl I X F _)).trans (cohomologyFunctor_map_id_apply X p x))
  mul_zero_eq_smul n a x :=
    (sigma_cohomologyMul_congr I X F p (Nat.zero_add n) (le_refl (0 + n))
      (Nat.le_add_left n 0) (a : A) a.2 x).trans
      (congrArg (Sigma.mk n)
        ((congrArg (fun φ : _ ⟶ _ ↦ ((cohomologyFunctor X p).map φ).hom x)
          (idealPowerSmul_self I X F (Nat.le_add_left n 0) (a : A) a.2)).trans
          (cohomologyFunctor_map_smul_id_apply X p (a : A) x)))
  mul_mul _ _ _ a b c x hc := sigma_cohomologyMul_mul I X F p a.2 b.2 c.2 hc x

/-! ### The uniform bound -/

/-- The module `⨁ₙ Hᵖ(X, Iⁿℱ)` is finite over the Rees algebra `⨁ₙ Iⁿ`; reducible, as an
abbreviation. -/
abbrev IsCohomologyReesFinite : Prop :=
  (cohomologyIdealPowerSystem I X F p).IsReesFinite

/-- If `⨁ₙ Hᵖ(X, Iⁿℱ)` is finite over the Rees algebra of `I` and `A` is Noetherian, there is a `c`
such that the image of `Hᵖ(X, Iʳℱ)` in `Hᵖ(X, ℱ)` is contained in `Iʳ⁻ᶜ Hᵖ(X, ℱ)` for `r ≥ c`, and
`Hᵖ(X, Iᵏℱ) ⟶ Hᵖ(X, ℱ)` and `Hᵖ(X, Iᵏℱ) ⟶ Hᵖ(X, Iᵐℱ)` have the same kernel for `k ≥ m + c`. -/
theorem exists_uniform_bound_cohomology [IsNoetherianRing A]
    (p : ℕ) (hfin : (cohomologyIdealPowerSystem I X F p).IsReesFinite) :
    ∃ c : ℕ,
      (∀ r : ℕ, c ≤ r → LinearMap.range (cohomologyProj I X F p r) ≤
        I ^ (r - c) • (⊤ : Submodule A (cohomology X F p))) ∧
      (∀ (m k : ℕ) (hmk : m + c ≤ k),
        LinearMap.ker (cohomologyProj I X F p k) =
          LinearMap.ker (cohomologyTr I X F p
            (show m ≤ k from le_trans (Nat.le_add_right m c) hmk))) := by
  have hnoe := (cohomologyIdealPowerSystem I X F p).isNoetherianSystem_of_isReesFinite hfin
  obtain ⟨c, h1, h2⟩ :=
    (cohomologyIdealPowerSystem I X F p).toIdealPowerSystem.exists_uniform_bound hnoe
  refine ⟨c, fun r hr ↦ (h1 r hr).trans (le_of_eq ?_), h2⟩
  rw [Ideal.map_id]

end DCAG.Cohomology.FormalFunctions

end
