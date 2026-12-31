/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Points/ModuleStalkSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.Schemes.Points.StalkSpecialization

/-!
# The stalk of a quasi-coherent module at a generalization

For a quasi-coherent module `F` on a scheme `X` and a specialization `y ⤳ x`, the map `F_x ⟶ F_y` is
the localization of the `𝒪_{X,x}`-module `F_x` at the prime of `𝒪_{X,x}` given by `y`. The result
for rings is `DCAG.StalkSpecialization.isLocalization_atPrime_stalkSpecializes`.

## Main definitions

* `DCAG.ModuleStalkSpecialization.stalkModule`: the `𝒪_{X,x}`-module `F_x`.
* `DCAG.ModuleStalkSpecialization.sectionsStalkModule`: the `Γ(X, U)`-module `F_x`, for `x ∈ U`.
* `DCAG.ModuleStalkSpecialization.germₗ`: the germ map `Γ(F, U) → F_x`, as a linear map.
* `DCAG.ModuleStalkSpecialization.stalkSpecializesModule`: the `𝒪_{X,x}`-module `F_y`.
* `DCAG.ModuleStalkSpecialization.stalkSpecializesₗ`: the map `F_x → F_y`, as a linear map.

## Main results

* `DCAG.ModuleStalkSpecialization.isLocalizedModule_atPrime_map_of_submonoid_le`: the localization
  of a module at a prime is the localization of a partial localization.
* `DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ`: for `U` affine, `F_x` is the
  localization of `Γ(F, U)` at the prime of `x`.
* `DCAG.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes`: `F_y` is the
  localization of `F_x`.

## Implementation notes

The module structures are definitions, introduced by `letI`: instance search does not unfold
`Scheme.Modules.presheaf`, and `stalkSpecializesModule` as an instance would relate the stalks at
all pairs of points.

## References

* [Stacks Project, Tag 02OJ](https://stacks.math.columbia.edu/tag/02OJ)
* [Stacks Project, Tag 05AT](https://stacks.math.columbia.edu/tag/05AT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.ModuleStalkSpecialization

/-! ### Localization of a localization, for modules -/

/-- If `f : M → M₁` is the localization at `S₁` and `g ∘ₗ f` the one at a larger submonoid `S₂`,
then `g` is the localization of `M₁` at `S₂`. -/
theorem isLocalizedModule_of_le_of_comp {R : Type*} [CommSemiring R]
    {M M₁ M₂ : Type*} [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R M] [Module R M₁] [Module R M₂] (S₁ S₂ : Submonoid R) (hS : S₁ ≤ S₂)
    (f : M →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) [IsLocalizedModule S₁ f]
    [IsLocalizedModule S₂ (g ∘ₗ f)] : IsLocalizedModule S₂ g := by
  have h := IsLocalizedModule.lift_unique S₁ f (g ∘ₗ f)
    (fun x ↦ IsLocalizedModule.map_units (g ∘ₗ f) ⟨x.1, hS x.2⟩) g rfl
  rw [← h]
  exact inferInstanceAs (IsLocalizedModule S₂ (IsLocalizedModule.liftOfLE S₁ S₂ hS f (g ∘ₗ f)))

section Algebra

variable {R : Type*} [CommRing R] {q : Ideal R} [hq : q.IsPrime]

/-- An element outside the prime `q` is outside `q S`, for the localization `S` of `R` at a
submonoid missing `q`. -/
private theorem notMem_map_of_notMem_of_le {N : Submonoid R} (hNq : N ≤ q.primeCompl) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization N S] {a : R} (ha : a ∉ q) :
    algebraMap R S a ∉ Ideal.map (algebraMap R S) q := by
  have hdisj : Disjoint (N : Set R) (q : Set R) :=
    Set.disjoint_left.mpr fun _ hb hqb ↦ hNq hb hqb
  have hunder : (Ideal.map (algebraMap R S) q).under R = q :=
    IsLocalization.under_map_of_isPrime_disjoint N S hq hdisj
  exact fun hmem ↦ ha (hunder ▸ Ideal.mem_comap.mpr hmem)

/-- The image in `S` of the complement of `q` is in the complement of `q S`. -/
private theorem algebraMapSubmonoid_le_primeCompl_map_of_le {N : Submonoid R}
    (hNq : N ≤ q.primeCompl) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization N S]
    [(Ideal.map (algebraMap R S) q).IsPrime] :
    Algebra.algebraMapSubmonoid S q.primeCompl ≤ (Ideal.map (algebraMap R S) q).primeCompl := by
  rintro _ ⟨a, ha, rfl⟩
  exact notMem_map_of_notMem_of_le hNq S ha

/-- An element of the complement of `q S` has a multiple in the image of the complement of `q`. -/
private theorem exists_mul_mem_algebraMapSubmonoid_of_le {N : Submonoid R} (hNq : N ≤ q.primeCompl)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization N S]
    [hmp : (Ideal.map (algebraMap R S) q).IsPrime]
    (z : (Ideal.map (algebraMap R S) q).primeCompl) :
    ∃ m : S, m * z ∈ Algebra.algebraMapSubmonoid S q.primeCompl := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj N (z : S)
  refine ⟨algebraMap R S s, a, ?_, by rw [← hs, mul_comm]⟩
  intro hmemq
  refine z.2 ?_
  have hmul : algebraMap R S s * (z : S) ∈ Ideal.map (algebraMap R S) q := by
    rw [mul_comm, hs]
    exact Ideal.mem_map_of_mem _ hmemq
  exact (hmp.mem_or_mem hmul).resolve_left (notMem_map_of_notMem_of_le hNq S (hNq s.2))

/-- Let `S` and `M₁` be the localizations of `R` and `M` at a submonoid missing the prime `q`. If
the composite of `f : M → M₁` with `g : M₁ → M₂` is the localization of `M` at `q`, then `g` is the
localization of `M₁` at `q S`. -/
theorem isLocalizedModule_atPrime_map_of_submonoid_le {N : Submonoid R}
    (hNq : N ≤ q.primeCompl) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization N S]
    [(Ideal.map (algebraMap R S) q).IsPrime]
    {M M₁ M₂ : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [AddCommMonoid M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    (f : M →ₗ[R] M₁) [IsLocalizedModule N f] (g : M₁ →ₗ[S] M₂)
    [IsLocalizedModule q.primeCompl (g.restrictScalars R ∘ₗ f)] :
    IsLocalizedModule.AtPrime (Ideal.map (algebraMap R S) q) g := by
  have : IsLocalizedModule q.primeCompl (g.restrictScalars R) :=
    isLocalizedModule_of_le_of_comp N q.primeCompl hNq f (g.restrictScalars R)
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid S q.primeCompl) g :=
    IsLocalizedModule.of_restrictScalars q.primeCompl g
  exact IsLocalizedModule.of_exists_mul_mem _ _
    (algebraMapSubmonoid_le_primeCompl_map_of_le hNq S)
    (exists_mul_mem_algebraMapSubmonoid_of_le hNq S) g

end Algebra

/-- Localizations at equal primes are the same. -/
private theorem isLocalizedModule_atPrime_of_eq {R M N : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {I J : Ideal R} [I.IsPrime] [J.IsPrime]
    (hIJ : I = J) {f : M →ₗ[R] N} (hf : IsLocalizedModule.AtPrime I f) :
    IsLocalizedModule.AtPrime J f := by
  subst hIJ
  exact hf

/-! ### Stalks of modules on a scheme -/

variable {X : Scheme.{u}}

/-- The `𝒪_{X,x}`-module structure on the stalk at `x` of an `𝒪_X`-module. -/
@[instance_reducible]
noncomputable def stalkModule (F : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- The `Γ(X, U)`-module structure on the stalk at a point of `U`. -/
@[instance_reducible]
noncomputable def sectionsStalkModule (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    Module Γ(X, U) (F.presheaf.stalk x) :=
  letI := stalkModule F x
  Module.compHom _ (X.presheaf.germ U x hx).hom

/-- The germ map is semilinear: `PresheafOfModules.germ_smul` for `Scheme.Modules.presheaf`. -/
theorem germ_smul (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U)
    (r : Γ(X, U)) (m : Γ(F, U)) :
    letI := stalkModule F x
    F.presheaf.germ U x hx (r • m)
      = X.presheaf.germ U x hx r • F.presheaf.germ U x hx m :=
  PresheafOfModules.germ_smul F.val x U hx r m

/-- The germ map of an `𝒪_X`-module, as a `Γ(X, U)`-linear map. -/
noncomputable def germₗ (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    letI := sectionsStalkModule F hx
    Γ(F, U) →ₗ[Γ(X, U)] F.presheaf.stalk x :=
  letI := sectionsStalkModule F hx
  { toFun := F.presheaf.germ U x hx
    map_add' := map_add _
    map_smul' := fun r m ↦ germ_smul F hx r m }

/-- The scalar tower `Γ(X, U) → 𝒪_{X,x} → F_x`. -/
theorem isScalarTower_sectionsStalk (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    letI := (X.presheaf.germ U x hx).hom.toAlgebra
    letI := stalkModule F x
    letI := sectionsStalkModule F hx
    IsScalarTower Γ(X, U) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  let := stalkModule F x
  let := sectionsStalkModule F hx
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- A function on an affine open is outside the prime of a point of its basic open. -/
theorem mem_primeCompl_of_mem_basicOpen {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (a : Γ(X, U)) (ha : x ∈ X.basicOpen a) :
    a ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  rw [← IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal a]
  exact (X.mem_basicOpen a x hx).mp ha

/-- A function on an affine open outside the prime of `x` acts bijectively on the stalk at `x`. -/
theorem isUnit_smul_stalk (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (a : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) :
    letI := sectionsStalkModule F hx
    IsUnit ((algebraMap Γ(X, U) (Module.End Γ(X, U) (F.presheaf.stalk x))) (a : Γ(X, U))) := by
  let := stalkModule F x
  let := sectionsStalkModule F hx
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have hu : IsUnit (algebraMap (X.presheaf.stalk x)
      (Module.End (X.presheaf.stalk x) (F.presheaf.stalk x))
      (algebraMap Γ(X, U) (X.presheaf.stalk x) (a : Γ(X, U)))) :=
    ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (a : Γ(X, U))).mpr a.2).map _
  have hbij := (Module.End.isUnit_iff _).mp hu
  exact (Module.End.isUnit_iff _).mpr hbij

/-- On an affine open, two sections of a quasi-coherent module with the same germ at `x` have equal
multiples by a function outside the prime of `x`. -/
theorem exists_smul_eq_of_germ_eq (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (s t : Γ(F, U))
    (h : F.presheaf.germ U x hx s = F.presheaf.germ U x hx t) :
    ∃ c ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl, c • s = c • t := by
  obtain ⟨W, hxW, iU, iV, hres⟩ := TopCat.Presheaf.germ_eq F.presheaf x hx hx s t h
  obtain ⟨a, haW, hxa⟩ := hU.exists_basicOpen_le (⟨x, hxW⟩ : W) hx
  have hbU : X.basicOpen a ≤ U := haW.trans iU.le
  let := moduleOfLE F hbU
  have hloc : IsLocalizedModule.Away a (restrictₗ F hbU) :=
    isLocalizedModule_restrictₗ F hU a rfl hbU
  have hr : restrictₗ F hbU s = restrictₗ F hbU t := by
    change F.presheaf.map (homOfLE hbU).op s = F.presheaf.map (homOfLE hbU).op t
    have e₁ : F.presheaf.map (homOfLE hbU).op s
        = F.presheaf.map (homOfLE haW).op (F.presheaf.map iU.op s) := by
      rw [← Functor.map_comp_apply]; congr 1
    have e₂ : F.presheaf.map (homOfLE hbU).op t
        = F.presheaf.map (homOfLE haW).op (F.presheaf.map iV.op t) := by
      rw [← Functor.map_comp_apply]; congr 1
    rw [e₁, e₂, hres]
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers a)
    (restrictₗ F hbU)).mp hr
  exact ⟨c.1, Submonoid.powers_le.mpr (mem_primeCompl_of_mem_basicOpen hU hx a hxa) c.2,
    by simpa [Submonoid.smul_def] using hc⟩

/-- On an affine open, an element of the stalk at `x` of a quasi-coherent module has a multiple, by
a function outside the prime of `x`, that is the germ of a section. -/
theorem exists_germ_smul_eq_germ (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (m : F.presheaf.stalk x) :
    letI := stalkModule F x
    ∃ (s : Γ(F, U)) (c : Γ(X, U)), c ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl ∧
      X.presheaf.germ U x hx c • m = F.presheaf.germ U x hx s := by
  let := stalkModule F x
  obtain ⟨V, hxV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf m
  obtain ⟨a, haVU, hxa⟩ := hU.exists_basicOpen_le (⟨x, ⟨hxV, hx⟩⟩ : (V ⊓ U : X.Opens)) hx
  have hbU : X.basicOpen a ≤ U := haVU.trans inf_le_right
  have hbV : X.basicOpen a ≤ V := haVU.trans inf_le_left
  let := moduleOfLE F hbU
  have hloc : IsLocalizedModule.Away a (restrictₗ F hbU) :=
    isLocalizedModule_restrictₗ F hU a rfl hbU
  obtain ⟨⟨s, c⟩, hsc⟩ := IsLocalizedModule.surj (Submonoid.powers a) (restrictₗ F hbU)
    (F.presheaf.map (homOfLE hbV).op t)
  refine ⟨s, c.1,
    Submonoid.powers_le.mpr (mem_primeCompl_of_mem_basicOpen hU hx a hxa) c.2, ?_⟩
  have hsc' : (X.presheaf.map (homOfLE hbU).op (c : Γ(X, U))) •
      F.presheaf.map (homOfLE hbV).op t
      = F.presheaf.map (homOfLE hbU).op s := hsc
  have key := congrArg (F.presheaf.germ (X.basicOpen a) x hxa) hsc'
  rwa [germ_smul F hxa, F.presheaf.germ_res_apply, X.presheaf.germ_res_apply, ht,
    F.presheaf.germ_res_apply] at key

/-- On an affine open, the stalk at `x` of a quasi-coherent module is the localization of its
sections at the prime of `x`. -/
theorem isLocalizedModule_germₗ (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI := sectionsStalkModule F hx
    IsLocalizedModule.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal (germₗ F hx) := by
  let := stalkModule F x
  let := sectionsStalkModule F hx
  refine ⟨fun a ↦ isUnit_smul_stalk F hU hx a, fun m ↦ ?_, fun {s t} h ↦ ?_⟩
  · obtain ⟨s, c, hc, hcm⟩ := exists_germ_smul_eq_germ F hU hx m
    exact ⟨⟨s, ⟨c, hc⟩⟩, hcm⟩
  · obtain ⟨c, hc, hct⟩ := exists_smul_eq_of_germ_eq F hU hx s t h
    exact ⟨⟨c, hc⟩, hct⟩

/-! ### The comparison along a specialization -/

/-- `TopCat.Presheaf.germ_stalkSpecializes` for an `𝒪_X`-module, applied to a section. -/
theorem germ_stalkSpecializes_apply (F : X.Modules) {U : X.Opens} {x y : X} (hx : x ∈ U)
    (h : y ⤳ x) (s : Γ(F, U)) :
    F.presheaf.stalkSpecializes h (F.presheaf.germ U x hx s)
      = F.presheaf.germ U y (h.mem_open U.isOpen hx) s :=
  congrArg (fun f ↦ (ConcreteCategory.hom f) s)
    (TopCat.Presheaf.germ_stalkSpecializes F.presheaf hx h)

/-- `TopCat.Presheaf.germ_stalkSpecializes` for the structure sheaf, applied to a section. -/
theorem ringGerm_stalkSpecializes_apply {U : X.Opens} {x y : X} (hx : x ∈ U)
    (h : y ⤳ x) (r : Γ(X, U)) :
    X.presheaf.stalkSpecializes h (X.presheaf.germ U x hx r)
      = X.presheaf.germ U y (h.mem_open U.isOpen hx) r :=
  congrArg (fun f ↦ (ConcreteCategory.hom f) r)
    (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hx h)

/-- The map `F_x ⟶ F_y` of a specialization is semilinear along `𝒪_{X,x} ⟶ 𝒪_{X,y}`. -/
theorem stalkSpecializes_smul (F : X.Modules) {x y : X} (h : y ⤳ x)
    (r : X.presheaf.stalk x) (m : F.presheaf.stalk x) :
    letI := stalkModule F x
    letI := stalkModule F y
    F.presheaf.stalkSpecializes h (r • m)
      = X.presheaf.stalkSpecializes h r • F.presheaf.stalkSpecializes h m := by
  let := stalkModule F x
  let := stalkModule F y
  obtain ⟨V, hxV, u, hu⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  obtain ⟨W, hxW, t, ht⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf m
  have hxZ : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  have hur : X.presheaf.germ (V ⊓ W) x hxZ
      (X.presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op u) = r := by
    rwa [X.presheaf.germ_res_apply]
  have htm : F.presheaf.germ (V ⊓ W) x hxZ
      (F.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op t) = m := by
    rwa [F.presheaf.germ_res_apply]
  rw [← hur, ← htm, ← germ_smul F hxZ, germ_stalkSpecializes_apply F hxZ h,
    germ_stalkSpecializes_apply F hxZ h, ringGerm_stalkSpecializes_apply hxZ h,
    germ_smul F (h.mem_open (V ⊓ W).isOpen hxZ)]

/-- The `𝒪_{X,x}`-module structure on the stalk at `y`, for `y ⤳ x`. -/
@[instance_reducible]
noncomputable def stalkSpecializesModule (F : X.Modules) {x y : X} (h : y ⤳ x) :
    Module (X.presheaf.stalk x) (F.presheaf.stalk y) :=
  letI := stalkModule F y
  Module.compHom _ (X.presheaf.stalkSpecializes h).hom

/-- The scalar tower `Γ(X, U) → 𝒪_{X,x} → F_y`, for `y ⤳ x` and `x ∈ U`. -/
theorem isScalarTower_stalkSpecializes (F : X.Modules) {U : X.Opens} {x y : X} (hx : x ∈ U)
    (h : y ⤳ x) :
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    letI := stalkModule F y
    letI := stalkSpecializesModule F h
    letI := sectionsStalkModule F (h.mem_open U.isOpen hx)
    IsScalarTower Γ(X, U) (X.presheaf.stalk x) (F.presheaf.stalk y) :=
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let := stalkModule F y
  let := stalkSpecializesModule F h
  let := sectionsStalkModule F (h.mem_open U.isOpen hx)
  IsScalarTower.of_algebraMap_smul fun r m ↦ by
    change (X.presheaf.stalkSpecializes h) (X.presheaf.germ U x hx r) • m
      = X.presheaf.germ U y (h.mem_open U.isOpen hx) r • m
    rw [ringGerm_stalkSpecializes_apply hx h]

/-- The comparison `F_x ⟶ F_y` along a specialization `y ⤳ x`, as an `𝒪_{X,x}`-linear map. -/
noncomputable def stalkSpecializesₗ (F : X.Modules) {x y : X} (h : y ⤳ x) :
    letI := stalkModule F x
    letI := stalkSpecializesModule F h
    F.presheaf.stalk x →ₗ[X.presheaf.stalk x] F.presheaf.stalk y :=
  letI := stalkModule F x
  letI := stalkSpecializesModule F h
  { toFun := F.presheaf.stalkSpecializes h
    map_add' := map_add _
    map_smul' := stalkSpecializes_smul F h }

/-- `DCAG.ModuleStalkSpecialization.germ_stalkSpecializes_apply` for
`DCAG.ModuleStalkSpecialization.stalkSpecializesₗ`: the comparison carries the germ at `x` of
a section to its germ at `y`. The two statements are definitionally the same, but a `rw` cannot
see through the structure literal `stalkSpecializesₗ` is. -/
theorem stalkSpecializesₗ_germ (F : X.Modules) {U : X.Opens} {x y : X} (hx : x ∈ U)
    (h : y ⤳ x) (s : Γ(F, U)) :
    letI := stalkModule F x
    letI := stalkSpecializesModule F h
    stalkSpecializesₗ F h (F.presheaf.germ U x hx s)
      = F.presheaf.germ U y (h.mem_open U.isOpen hx) s :=
  germ_stalkSpecializes_apply F hx h s

/-- On an affine open the prime ideal of a generization is contained in that of the point. -/
private theorem primeIdealOf_le_of_specializes {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : y ⤳ x) :
    (hU.primeIdealOf ⟨y, hy⟩).asIdeal ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
  (PrimeSpectrum.le_iff_specializes _ _).mpr <|
    ((subtype_specializes_iff (⟨y, hy⟩ : U) ⟨x, hx⟩).mpr h).map
      (Scheme.homeoOfIso hU.isoSpec).continuous

/-- Let `q ≤ p` be primes of `R`, and `A` and `B` the localizations of `R` at `p` and `q`. If
`f : M → P` is a localization at `p`, `g : P → Q` is `A`-linear and `g ∘ f` is a localization at
`q`, then `g` is a localization at the prime of `A` under the maximal ideal of `B`. -/
private theorem isLocalizedModule_atPrime_under_maximalIdeal {R A M P Q : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {p q : Ideal R} [p.IsPrime] [q.IsPrime] (hqp : q ≤ p)
    [IsLocalization.AtPrime A p] (B : Type*) [CommRing B] [IsLocalRing B] [Algebra R B]
    [IsLocalization.AtPrime B q] [Algebra A B] [IsScalarTower R A B] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P] [AddCommGroup Q] [Module R Q]
    [Module A Q] [IsScalarTower R A Q] {f : M →ₗ[R] P} (hf : IsLocalizedModule p.primeCompl f)
    (g : P →ₗ[A] Q) (hg : IsLocalizedModule q.primeCompl (g.restrictScalars R ∘ₗ f)) :
    IsLocalizedModule.AtPrime ((IsLocalRing.maximalIdeal B).under A) g := by
  have : (q.map (algebraMap R A)).IsPrime := StalkSpecialization.isPrime_map_of_le hqp _
  have : IsLocalization.AtPrime B (q.map (algebraMap R A)) :=
    StalkSpecialization.isLocalization_atPrime_map_of_le hqp A B
  exact isLocalizedModule_atPrime_of_eq
    (IsLocalization.AtPrime.under_maximalIdeal B (q.map (algebraMap R A))).symm
    (isLocalizedModule_atPrime_map_of_submonoid_le (N := p.primeCompl)
      (fun _ ha hqa ↦ ha (hqp hqa)) A f g)

/-- For a quasi-coherent module `F` and `y ⤳ x`, the map `F_x ⟶ F_y` is the localization of the
`𝒪_{X,x}`-module `F_x` at the inverse image of the maximal ideal of `𝒪_{X,y}`. -/
theorem isLocalizedModule_atPrime_stalkSpecializes (F : X.Modules) [F.IsQuasicoherent]
    {x y : X} (h : y ⤳ x) :
    letI : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
      (X.presheaf.stalkSpecializes h).hom.toAlgebra
    letI := stalkModule F x
    letI := stalkSpecializesModule F h
    IsLocalizedModule.AtPrime
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk y)).under (X.presheaf.stalk x))
      (stalkSpecializesₗ F h) := by
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let := stalkModule F x
  let := stalkModule F y
  let := stalkSpecializesModule F h
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hyU : y ∈ U := h.mem_open U.2 hxU
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  let : Algebra Γ(X, U) (X.presheaf.stalk y) := (X.presheaf.germ U y hyU).hom.toAlgebra
  let := sectionsStalkModule F hxU
  let := sectionsStalkModule F hyU
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk _
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    hU.isLocalization_stalk _
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun r ↦ (ringGerm_stalkSpecializes_apply hxU h r).symm)
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    isScalarTower_sectionsStalk F hxU
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (F.presheaf.stalk y) :=
    isScalarTower_stalkSpecializes F hxU h
  have hcomp : (stalkSpecializesₗ F h).restrictScalars Γ(X, U) ∘ₗ germₗ F hxU = germₗ F hyU :=
    LinearMap.ext fun s ↦ germ_stalkSpecializes_apply F hxU h s
  exact isLocalizedModule_atPrime_under_maximalIdeal (primeIdealOf_le_of_specializes hU hxU hyU h)
    (X.presheaf.stalk y) (isLocalizedModule_germₗ F hU hxU) (stalkSpecializesₗ F h)
    (hcomp ▸ isLocalizedModule_germₗ F hU hyU)

end DCAG.ModuleStalkSpecialization
