/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/ThickeningRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentAffineDerivations
public import SchemeTheory.MorphismsOfSchemes.Smooth.SmoothFormallySmooth

/-!
# The conormal module of an affine first-order thickening, and restriction to a basic open

Let `i : T ⟶ T'` be a first-order thickening of schemes with `T'` affine. Writing
`A' = Γ(T', ⊤)` and `A = Γ(T, ⊤)`, the map `i.appTop : A' ⟶ A` is a surjection whose kernel
`I` is square-zero, so that `I` — the *conormal module* `𝒞_{T/T'}` of the thickening — is a
module not merely over `A'` but over `A`. This file provides that module structure and the
two further ingredients that step (II) of the proof of [Stacks Project, Tag 02H6] needs before
the Čech argument can start:

* the chart-independent description of derivations of `DCAG.Smooth`, restated for an arbitrary
  module over `Γ(T, ⊤)` rather than for the global sections of a sheaf of modules, so that it
  applies to the conormal module; and
* the restriction of the thickening to a basic open of `T'`, which is again a first-order
  thickening of affine schemes, with its closed subscheme the matching basic open of `T`.

## Main definitions

* `DCAG.Smooth.kerModule` is the module structure over the quotient on the square-zero kernel
  of a surjection of commutative rings, and `DCAG.Smooth.kerModuleOfRingHom` is its restriction
  of scalars along a ring map into the quotient.
* `DCAG.Smooth.moduleOfAppLE` and `DCAG.Smooth.moduleOfAppLEBase` are the analogues of
  `DCAG.Smooth.moduleAppLE` and `DCAG.Smooth.moduleAppLEBase` for a bare module over
  `Γ(T, U)` instead of the sections of a sheaf of modules.

## Main results

* `DCAG.Smooth.kerModule_smul`: the action of the quotient on the square-zero kernel is the
  action of the ring, read through any preimage.
* `DCAG.Smooth.existsUnique_linearMap_comp_pullbackD_of_module`: for `V` an affine open of `S`,
  `W` an affine open of `X` with `W ≤ f ⁻¹ᵁ V`, `T` affine and `a : T ⟶ X` mapping into `W`,
  every `Γ(S, V)`-derivation of `Γ(X, W)` with values in a `Γ(T, ⊤)`-module `M` is induced by
  exactly one `Γ(T, ⊤)`-linear map `Γ(a^*Ω_{X/S}, ⊤) ⟶ M`.
* `DCAG.Smooth.surjective_appTop_of_isFirstOrderThickening` and
  `DCAG.Smooth.ker_appTop_sq_eq_bot`: the ring-level presentation of an affine first-order
  thickening as a surjection with square-zero kernel.
* `DCAG.Smooth.preimage_basicOpen_appTop`: the closed subscheme of the thickening restricted to
  a basic open `D(g)` of `T'` is the basic open of `T` cut out by the image of `g`.
* `DCAG.Smooth.isFirstOrderThickening_basicOpen`: the restriction of a first-order thickening
  to a basic open of `T'` is a first-order thickening, and
  `DCAG.Smooth.isAffine_basicOpen_of_isFirstOrderThickening` records that both of its schemes
  are affine.

## Implementation notes

The module structure on the kernel is built in two steps. A square-zero ideal `I` of `A'` is
annihilated by itself, so `Module.IsTorsionBySet.module` makes it a module over `A' ⧸ I`;
composing with the ring isomorphism `A ≃ A' ⧸ RingHom.ker π` of
`RingHom.quotientKerEquivOfSurjective` transports that to a module over `A`. Taking the ideal to
be literally `RingHom.ker π`, rather than an ideal assumed equal to it, is what keeps the second
step free of transport along an equality of ideals.

`DCAG.Smooth.existsUnique_linearMap_comp_pullbackD_of_module` is deduced from
`DCAG.Smooth.existsUnique_linearMap_comp_pullbackD` by presenting `M` as the global sections of
a sheaf of modules with `DCAG.Modules.exists_modules_globalSections`; the derivation is carried
across by `LinearMap.compDer`, which is legitimate because the `Γ(X, W)`-module structures on
both sides are restrictions of scalars of the `Γ(T, ⊤)`-module structures along the same ring
map, so a `Γ(T, ⊤)`-linear map between them is automatically `Γ(X, W)`-linear.

For the restriction to a basic open nothing new is needed beyond
`DCAG.Smooth.isFirstOrderThickening_morphismRestrict`: the identification of the preimage of
`D(g)` is `AlgebraicGeometry.Scheme.preimage_basicOpen_top`, and affineness of the two schemes
follows from `AlgebraicGeometry.IsAffineOpen.basicOpen` on `T'` and, on `T`, from the fact that
a closed subscheme of an affine scheme is affine.

## References

* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Tag 02H6](https://stacks.math.columbia.edu/tag/02H6)
* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

universe u

namespace DCAG.Smooth

/-! ### The square-zero kernel of a surjection as a module over the quotient -/

section Ker

variable {A A' : Type u} [CommRing A] [CommRing A'] {π : A' →+* A}

/-- A square-zero ideal is annihilated by itself, hence is a module over the quotient ring. This
is the auxiliary step towards `DCAG.Smooth.kerModule`. -/
@[instance_reducible]
noncomputable def kerQuotModule (h2 : RingHom.ker π ^ 2 = ⊥) :
    Module (A' ⧸ RingHom.ker π) (RingHom.ker π) :=
  Module.IsTorsionBySet.module (R := A') (M := (RingHom.ker π)) (I := RingHom.ker π) fun x a ↦ by
    have hm : (a : A') * (x : A') ∈ RingHom.ker π ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul a.2 x.2
    rw [h2] at hm
    ext
    simpa using hm

/-- **The conormal module of a square-zero extension.** For `π : A' →+* A` a surjection of
commutative rings whose kernel is square-zero, the kernel is a module over `A`: the action of
`A'` on it factors through `π`. -/
@[instance_reducible]
noncomputable def kerModule (hπ : Function.Surjective π) (h2 : RingHom.ker π ^ 2 = ⊥) :
    Module A (RingHom.ker π) :=
  letI := kerQuotModule h2
  Module.compHom _ (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom

/-- The defining property of `DCAG.Smooth.kerModule`: the element `π x` of `A` acts on the
kernel as `x` does. -/
theorem kerModule_smul (hπ : Function.Surjective π) (h2 : RingHom.ker π ^ 2 = ⊥) (x : A')
    (y : RingHom.ker π) :
    letI := kerModule hπ h2
    π x • y = x • y := by
  let := kerQuotModule h2
  change ((RingHom.quotientKerEquivOfSurjective hπ).symm (π x)) • y = x • y
  have h : (RingHom.quotientKerEquivOfSurjective hπ).symm (π x) = Ideal.Quotient.mk _ x := by
    rw [RingEquiv.symm_apply_eq]; rfl
  rw [h]; rfl

end Ker

/-! ### Module structures along `appLE` for a bare module -/

/-- The `Γ(X, W)`-module structure on a `Γ(T, U)`-module `M`, for `a : T ⟶ X` and
`U ≤ a ⁻¹ᵁ W`, obtained by restricting scalars along `a.appLE W U`. This is the analogue of
`DCAG.Smooth.moduleAppLE` for a module that is not given as the sections of a sheaf. -/
@[instance_reducible]
noncomputable def moduleOfAppLE {X T : Scheme.{u}} (a : T ⟶ X) {W : X.Opens} {U : T.Opens}
    (hUW : U ≤ a ⁻¹ᵁ W) (M : Type*) [AddCommGroup M] [Module Γ(T, U) M] : Module Γ(X, W) M :=
  Module.compHom _ (a.appLE W U hUW).hom

/-- The scalar tower `Γ(X, W) → Γ(T, U) → M`. -/
theorem isScalarTowerOfAppLE {X T : Scheme.{u}} (a : T ⟶ X) {W : X.Opens} {U : T.Opens}
    (hUW : U ≤ a ⁻¹ᵁ W) (M : Type*) [AddCommGroup M] [Module Γ(T, U) M] :
    letI := algebraAppLE a hUW
    letI := moduleOfAppLE a hUW M
    IsScalarTower Γ(X, W) Γ(T, U) M :=
  let := algebraAppLE a hUW
  let := moduleOfAppLE a hUW M
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The `Γ(S, V)`-module structure on a `Γ(T, U)`-module `M` obtained by restricting scalars
along the composite `Γ(S, V) ⟶ Γ(X, W) ⟶ Γ(T, U)`. -/
@[instance_reducible]
noncomputable def moduleOfAppLEBase {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) {V : S.Opens}
    {W : X.Opens} {U : T.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) (M : Type*)
    [AddCommGroup M] [Module Γ(T, U) M] : Module Γ(S, V) M :=
  Module.compHom _ (f.appLE V W hWV ≫ a.appLE W U hUW).hom

/-- The scalar tower `Γ(S, V) → Γ(X, W) → M`. -/
theorem isScalarTowerOfAppLEBase {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) {V : S.Opens}
    {W : X.Opens} {U : T.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) (M : Type*)
    [AddCommGroup M] [Module Γ(T, U) M] :
    letI := algebraAppLE f hWV
    letI := moduleOfAppLE a hUW M
    letI := moduleOfAppLEBase f a hWV hUW M
    IsScalarTower Γ(S, V) Γ(X, W) M :=
  let := algebraAppLE f hWV
  let := moduleOfAppLE a hUW M
  let := moduleOfAppLEBase f a hWV hUW M
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-! ### Chart independence for a bare module -/

/-- **Derivations at an affine chart are the linear maps out of the sections of `a^*Ω_{X/S}`,
for an arbitrary coefficient module.** Let `f : X ⟶ S` be a morphism of schemes, let `V` be an
affine open of `S` and `W` an affine open of `X` with `W ≤ f ⁻¹ᵁ V`, let `T` be an affine scheme
and `a : T ⟶ X` a morphism mapping into `W`, and let `M` be a module over `Γ(T, ⊤)`. Every
`Γ(S, V)`-derivation of `Γ(X, W)` with values in `M` is induced by exactly one `Γ(T, ⊤)`-linear
map `Γ(a^*Ω_{X/S}, ⊤) ⟶ M`.

This is `DCAG.Smooth.existsUnique_linearMap_comp_pullbackD` with the coefficients freed from
the requirement of being the global sections of a sheaf of modules on `T`, which is what makes
it applicable to the conormal module `DCAG.Smooth.kerModule` of a first-order thickening. -/
theorem existsUnique_linearMap_comp_pullbackD_of_module {X S T : Scheme.{u}} (f : X ⟶ S)
    (a : T ⟶ X) {V : S.Opens} {W : X.Opens} [IsAffine T] (M : Type u) [AddCommGroup M]
    [Module Γ(T, (⊤ : T.Opens)) M] (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V) (hUW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W) :
    letI := algebraAppLE f hWV
    letI := moduleOfAppLE a hUW M
    letI := moduleOfAppLEBase f a hWV hUW M
    ∀ δ : Derivation Γ(S, V) Γ(X, W) M,
      ∃! θ : Γ(pullbackCotangentSheaf f a, (⊤ : T.Opens)) →ₗ[Γ(T, ⊤)] M,
        ∀ b : Γ(X, W), θ (pullbackD f a W hUW b) = δ b := by
  let := algebraAppLE f hWV
  let := algebraAppLE a hUW
  let := moduleOfAppLE a hUW M
  let := moduleOfAppLEBase f a hWV hUW M
  let := isScalarTowerOfAppLE a hUW M
  let := isScalarTowerOfAppLEBase f a hWV hUW M
  intro δ
  obtain ⟨N, e, -⟩ := DCAG.Modules.exists_modules_globalSections T M
  let := moduleAppLE a N hUW
  let := moduleAppLEBase f a N hWV hUW
  let := isScalarTowerAppLE a N hUW
  let := isScalarTowerAppLEBase f a N hWV hUW
  -- transport the derivation along `e : M ≃ₗ[Γ(T, ⊤)] Γ(N, ⊤)`
  let eB : M →ₗ[Γ(X, W)] Γ(N, (⊤ : T.Opens)) := e.toLinearMap.restrictScalars Γ(X, W)
  obtain ⟨θ', hθ', huniq'⟩ :=
    existsUnique_linearMap_comp_pullbackD f a N hV hW hWV hUW (eB.compDer δ)
  refine ⟨e.symm.toLinearMap ∘ₗ θ', fun b ↦ ?_, fun θ hθ ↦ ?_⟩
  · change e.symm (θ' (pullbackD f a W hUW b)) = δ b
    rw [hθ' b]
    exact e.symm_apply_apply (δ b)
  · have hθe : e.toLinearMap ∘ₗ θ = θ' := huniq' _ fun b ↦ by
      change e (θ (pullbackD f a W hUW b)) = eB (δ b)
      rw [hθ b]; rfl
    refine LinearMap.ext fun y ↦ ?_
    have h := LinearMap.congr_fun hθe y
    change e (θ y) = θ' y at h
    change θ y = e.symm (θ' y)
    rw [← h, e.symm_apply_apply]

/-! ### The ring-level presentation of an affine first-order thickening -/

variable {T T' : Scheme.{u}}

/-- The map on global sections induced by a closed immersion of affine schemes is surjective. -/
theorem surjective_appTop_of_isFirstOrderThickening [IsAffine T'] {i : T ⟶ T'}
    (hi : Thickenings.IsFirstOrderThickening i) : Function.Surjective i.appTop.hom :=
  let := hi.1
  (IsClosedImmersion.isAffine_surjective_of_isAffine i).2

/-- The kernel on global sections of a first-order thickening of affine schemes is
square-zero. -/
theorem ker_appTop_sq_eq_bot [IsAffine T'] {i : T ⟶ T'}
    (hi : Thickenings.IsFirstOrderThickening i) : RingHom.ker i.appTop.hom ^ 2 = ⊥ :=
  let := hi.1
  (ker_pow_eq_bot_iff_of_isAffine i 2).mp hi.2

/-- **The conormal module of an affine first-order thickening.** For `i : T ⟶ T'` a first-order
thickening with `T'` affine, the kernel of `Γ(T', ⊤) ⟶ Γ(T, ⊤)` is a module over `Γ(T, ⊤)`. -/
@[instance_reducible]
noncomputable def thickeningKerModule [IsAffine T'] {i : T ⟶ T'}
    (hi : Thickenings.IsFirstOrderThickening i) :
    Module Γ(T, (⊤ : T.Opens)) (RingHom.ker i.appTop.hom) :=
  kerModule (surjective_appTop_of_isFirstOrderThickening hi) (ker_appTop_sq_eq_bot hi)

/-- The action of `Γ(T, ⊤)` on the conormal module of an affine first-order thickening is the
action of any preimage in `Γ(T', ⊤)`. -/
theorem thickeningKerModule_smul [IsAffine T'] {i : T ⟶ T'}
    (hi : Thickenings.IsFirstOrderThickening i) (x : Γ(T', (⊤ : T'.Opens)))
    (y : RingHom.ker i.appTop.hom) :
    letI := thickeningKerModule hi
    i.appTop.hom x • y = x • y :=
  kerModule_smul (surjective_appTop_of_isFirstOrderThickening hi) (ker_appTop_sq_eq_bot hi) x y

/-! ### Restriction of a thickening to a basic open -/

/-- **A first-order thickening restricts to a first-order thickening over a basic open.** -/
theorem isFirstOrderThickening_basicOpen {i : T ⟶ T'}
    (hi : Thickenings.IsFirstOrderThickening i) (g : Γ(T', (⊤ : T'.Opens))) :
    Thickenings.IsFirstOrderThickening (i ∣_ T'.basicOpen g) :=
  isFirstOrderThickening_morphismRestrict hi _

/-- Both schemes of a first-order thickening of an affine scheme restricted to a basic open are
affine: the basic open of `T'` is affine, and its preimage in `T` is a closed subscheme of
it. -/
theorem isAffine_basicOpen_of_isFirstOrderThickening [IsAffine T'] {i : T ⟶ T'}
    (hi : Thickenings.IsFirstOrderThickening i) (g : Γ(T', (⊤ : T'.Opens))) :
    IsAffine (T'.basicOpen g : Scheme.{u}) ∧
      IsAffine ((i ⁻¹ᵁ T'.basicOpen g : T.Opens) : Scheme.{u}) := by
  have hg : IsAffine (T'.basicOpen g : Scheme.{u}) := (isAffineOpen_top T').basicOpen g
  refine ⟨hg, ?_⟩
  have hci : IsClosedImmersion (i ∣_ T'.basicOpen g) := (isFirstOrderThickening_basicOpen hi g).1
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine (i ∣_ T'.basicOpen g)).1

end DCAG.Smooth

end
