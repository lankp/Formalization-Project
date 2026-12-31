/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Presheaf.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras

/-!
# Symmetric powers of a presheaf of modules

Let `F` be a presheaf of modules over a presheaf of commutative rings.

## Main definitions

* `SymmetricAlgebra.mapₛₗ`: the homomorphism of symmetric algebras of a semilinear map.
* `PresheafOfModules.symPow`: the presheaf of `n`-th symmetric powers of the sections of `F`.
* `DCAG.GradedAlgebra.cmpSections`: the map from the `n`-th symmetric power to the part of degree
  `n` of a graded algebra with commuting generators from `F`.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/
@[expose] public section

open CategoryTheory Opposite

universe v u w a

namespace SymmetricAlgebra

/-! ### Base change of the symmetric algebra along a ring homomorphism -/

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module S N]

/-- `SymmetricAlgebra S N` viewed as an `R`-algebra by restricting scalars along a ring homomorphism
`φ : R →+* S`. -/
@[instance_reducible]
noncomputable def algebraOfRingHom (φ : R →+* S) : Algebra R (SymmetricAlgebra S N) :=
  ((algebraMap S (SymmetricAlgebra S N)).comp φ).toAlgebra

/-- The linear map `M → SymmetricAlgebra S N` of a semilinear map `M → N`. -/
noncomputable def ιCompₛₗ (φ : R →+* S) (u : M →ₛₗ[φ] N) :
    letI := algebraOfRingHom (N := N) φ
    M →ₗ[R] SymmetricAlgebra S N :=
  letI := algebraOfRingHom (N := N) φ
  { toFun := fun m => SymmetricAlgebra.ι S N (u m)
    map_add' := fun m m' => by rw [map_add, map_add]
    map_smul' := fun r m => by
      change SymmetricAlgebra.ι S N (u (r • m)) = r • SymmetricAlgebra.ι S N (u m)
      rw [map_smulₛₗ, map_smul, Algebra.smul_def, Algebra.smul_def]
      rfl }

/-- The homomorphism of rings `SymmetricAlgebra R M →+* SymmetricAlgebra S N` of a semilinear map `u
: M → N`. It sends `ι m` to `ι (u m)`. -/
@[ega "II 1.7.1" "partial", ega "II 1.7.2", ega "II 4.1.2" "special case"]
noncomputable def mapₛₗ (φ : R →+* S) (u : M →ₛₗ[φ] N) :
    SymmetricAlgebra R M →+* SymmetricAlgebra S N :=
  letI := algebraOfRingHom (N := N) φ
  (SymmetricAlgebra.lift (ιCompₛₗ φ u)).toRingHom

/-- `mapₛₗ φ u` sends the generator `ι R M m` to `ι S N (u m)`. -/
@[simp]
theorem mapₛₗ_ι (φ : R →+* S) (u : M →ₛₗ[φ] N) (m : M) :
    mapₛₗ φ u (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι S N (u m) :=
  let := algebraOfRingHom (N := N) φ
  SymmetricAlgebra.lift_ι_apply (ιCompₛₗ φ u) m

/-- `mapₛₗ φ u` restricts to `φ` on the image of the base ring. -/
@[simp]
theorem mapₛₗ_algebraMap (φ : R →+* S) (u : M →ₛₗ[φ] N) (r : R) :
    mapₛₗ φ u (algebraMap R (SymmetricAlgebra R M) r) =
      algebraMap S (SymmetricAlgebra S N) (φ r) :=
  let := algebraOfRingHom (N := N) φ
  (SymmetricAlgebra.lift (ιCompₛₗ φ u)).commutes r

/-- Two homomorphisms of rings out of a symmetric algebra are equal if they agree on the ring and on
the generators. -/
theorem ringHom_ext {T : Type*} [Semiring T] {f g : SymmetricAlgebra R M →+* T}
    (h₁ : ∀ r : R, f (algebraMap R (SymmetricAlgebra R M) r) =
      g (algebraMap R (SymmetricAlgebra R M) r))
    (h₂ : ∀ m : M, f (SymmetricAlgebra.ι R M m) = g (SymmetricAlgebra.ι R M m)) : f = g := by
  refine RingHom.ext fun x => ?_
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact h₁ r
  | ι m => exact h₂ m
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `mapₛₗ φ u` is `φ`-semilinear: `mapₛₗ φ u (r • x) = φ r • mapₛₗ φ u x`. -/
theorem mapₛₗ_smul (φ : R →+* S) (u : M →ₛₗ[φ] N) (r : R) (x : SymmetricAlgebra R M) :
    mapₛₗ φ u (r • x) = φ r • mapₛₗ φ u x := by
  rw [Algebra.smul_def, map_mul, mapₛₗ_algebraMap, Algebra.smul_def]

/-- Base change along a composite: if `χ = ψ ∘ φ` and `v = w ∘ u` pointwise, then
`mapₛₗ χ v = mapₛₗ ψ w ∘ mapₛₗ φ u`. -/
@[ega "II 1.7.1" "partial"]
theorem mapₛₗ_eq_comp {T : Type*} [CommRing T] {P : Type*} [AddCommGroup P] [Module T P]
    {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T} (u : M →ₛₗ[φ] N) (w : N →ₛₗ[ψ] P)
    (v : M →ₛₗ[χ] P) (hχ : ∀ r, χ r = ψ (φ r)) (hv : ∀ m, v m = w (u m))
    (x : SymmetricAlgebra R M) : mapₛₗ χ v x = mapₛₗ ψ w (mapₛₗ φ u x) :=
  congrFun (congrArg (fun g : SymmetricAlgebra R M →+* SymmetricAlgebra T P => g.toFun)
    (ringHom_ext (f := mapₛₗ χ v) (g := (mapₛₗ ψ w).comp (mapₛₗ φ u))
      (fun r => by rw [mapₛₗ_algebraMap, RingHom.comp_apply, mapₛₗ_algebraMap, mapₛₗ_algebraMap,
        hχ])
      fun m => by rw [mapₛₗ_ι, RingHom.comp_apply, mapₛₗ_ι, mapₛₗ_ι, hv])) x

/-- Base change along the identity, in the propositional form the functoriality law of a
presheaf of modules provides. -/
theorem mapₛₗ_eq_self {φ : R →+* R} (u : M →ₛₗ[φ] M) (hφ : ∀ r, φ r = r) (hu : ∀ m, u m = m)
    (x : SymmetricAlgebra R M) : mapₛₗ φ u x = x :=
  congrFun (congrArg (fun g : SymmetricAlgebra R M →+* SymmetricAlgebra R M => g.toFun)
    (ringHom_ext (f := mapₛₗ φ u) (g := RingHom.id (SymmetricAlgebra R M))
      (fun r => (mapₛₗ_algebraMap ..).trans (congrArg _ (hφ r)))
      fun m => (mapₛₗ_ι ..).trans (congrArg _ (hu m)))) x

/-- Base change carries a product of degree-one generators to the product of their images. -/
private theorem mapₛₗ_prod_ι (φ : R →+* S) (u : M →ₛₗ[φ] N) {n : ℕ} (s : Fin n → M) :
    mapₛₗ φ u (∏ i : Fin n, SymmetricAlgebra.ι R M (s i)) =
      ∏ i : Fin n, SymmetricAlgebra.ι S N (u (s i)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => mapₛₗ_ι φ u (s i)

/-- Base change carries the `n`-th symmetric power into the `n`-th symmetric power. -/
theorem mapₛₗ_mem_symmetricPower (φ : R →+* S) (u : M →ₛₗ[φ] N) (n : ℕ)
    {x : SymmetricAlgebra R M} (hx : x ∈ SymPow.symmetricPower n R M) :
    mapₛₗ φ u x ∈ SymPow.symmetricPower n S N := by
  rw [symmetricPower_eq_span_prod_ι] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      rw [mapₛₗ_prod_ι]
      exact prod_ι_mem S _
  | zero => simpa only [map_zero] using Submodule.zero_mem _
  | add y z _ _ hy hz => simpa only [map_add] using Submodule.add_mem _ hy hz
  | smul r y _ hy => simpa only [mapₛₗ_smul] using Submodule.smul_mem _ (φ r) hy

/-! ### Lifting into a ring with commuting image -/

section LiftComm

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {T : Type*} [Ring T] [Module R T]
  {h₁ : ∀ (r : R) (x y : T), r • x * y = r • (x * y)}
  {h₂ : ∀ (r : R) (x y : T), x * r • y = r • (x * y)}
  {γ : M →ₗ[R] T} {hγ : ∀ m m' : M, γ m * γ m' = γ m' * γ m}

open scoped IsMulCommutative in
/-- Lifting out of the symmetric algebra into a ring with commuting image. -/
@[ega "II 1.7.14" "partial"]
theorem exists_liftComm
    (h₁ : ∀ (r : R) (x y : T), r • x * y = r • (x * y))
    (h₂ : ∀ (r : R) (x y : T), x * r • y = r • (x * y))
    (γ : M →ₗ[R] T) (hγ : ∀ m m' : M, γ m * γ m' = γ m' * γ m) :
    ∃ Φ : SymmetricAlgebra R M →+* T,
      (∀ m : M, Φ (SymmetricAlgebra.ι R M m) = γ m) ∧
        ∀ (r : R) (x : SymmetricAlgebra R M), Φ (r • x) = r • Φ x := by
  let _ : Algebra R T := Algebra.ofModule h₁ h₂
  let _ := Algebra.isMulCommutative_adjoin R (s := Set.range γ)
    (by rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ -; exact hγ m m')
  set f : M →ₗ[R] Algebra.adjoin R (Set.range γ) :=
    { toFun := fun m => ⟨γ m, Algebra.subset_adjoin ⟨m, rfl⟩⟩
      map_add' := fun m m' => Subtype.ext (map_add γ m m')
      map_smul' := fun r m => by exact Subtype.ext (map_smul γ r m) } with hf
  refine ⟨(Algebra.adjoin R (Set.range γ)).val.toRingHom.comp
    (SymmetricAlgebra.lift f).toRingHom, fun m => ?_, fun r x => ?_⟩
  · exact congrArg Subtype.val (SymmetricAlgebra.lift_ι_apply f m)
  · have hone : ((Algebra.adjoin R (Set.range γ)).val.toRingHom.comp
        (SymmetricAlgebra.lift f).toRingHom) (algebraMap R (SymmetricAlgebra R M) r) =
        r • (1 : T) := by
      change ((SymmetricAlgebra.lift f) (algebraMap R (SymmetricAlgebra R M) r) : T) = r • (1 : T)
      rw [AlgHom.commutes]
      change ((algebraMap R (Algebra.adjoin R (Set.range γ)) r : Algebra.adjoin R (Set.range γ)) :
        T) = r • (1 : T)
      rw [Subalgebra.coe_algebraMap]
      exact Algebra.algebraMap_eq_smul_one (A := T) r
    rw [Algebra.smul_def, map_mul, hone, h₁, one_mul]

/-- The homomorphism of rings `SymmetricAlgebra R M →+* T` of a linear map whose values commute. -/
noncomputable def liftComm
    (h₁ : ∀ (r : R) (x y : T), r • x * y = r • (x * y))
    (h₂ : ∀ (r : R) (x y : T), x * r • y = r • (x * y))
    (γ : M →ₗ[R] T) (hγ : ∀ m m' : M, γ m * γ m' = γ m' * γ m) :
    SymmetricAlgebra R M →+* T :=
  (exists_liftComm h₁ h₂ γ hγ).choose

/-- `liftComm` sends the generator `ι R M m` to `γ m`. -/
@[simp]
theorem liftComm_ι (m : M) : liftComm h₁ h₂ γ hγ (SymmetricAlgebra.ι R M m) = γ m :=
  (exists_liftComm h₁ h₂ γ hγ).choose_spec.1 m

/-- `liftComm` commutes with scalar multiplication by `R`. -/
theorem liftComm_smul (r : R) (x : SymmetricAlgebra R M) :
    liftComm h₁ h₂ γ hγ (r • x) = r • liftComm h₁ h₂ γ hγ x :=
  (exists_liftComm h₁ h₂ γ hγ).choose_spec.2 r x

/-- The value of `liftComm` on a product of degree-one generators is the corresponding ordered
product in the target. -/
theorem liftComm_prod_ι {n : ℕ} (s : Fin n → M) :
    liftComm h₁ h₂ γ hγ (∏ i : Fin n, SymmetricAlgebra.ι R M (s i)) =
      (List.ofFn fun i => γ (s i)).prod := by
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, liftComm_ι]

end LiftComm

end BaseChange

end SymmetricAlgebra

namespace SymPow

/-- The semilinear map between `n`-th symmetric powers of a semilinear map. -/
noncomputable def symMapₛₗ {R S : Type*} [CommRing R] [CommRing S]
    {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]
    (n : ℕ) (φ : R →+* S) (u : M →ₛₗ[φ] N) :
    SymPow.symmetricPower n R M →ₛₗ[φ] SymPow.symmetricPower n S N where
  toFun x := ⟨SymmetricAlgebra.mapₛₗ φ u x,
    SymmetricAlgebra.mapₛₗ_mem_symmetricPower φ u n x.2⟩
  map_add' x y := Subtype.ext (map_add (SymmetricAlgebra.mapₛₗ φ u) x.1 y.1)
  map_smul' r x := Subtype.ext (SymmetricAlgebra.mapₛₗ_smul φ u r x)

/-- The underlying element of `symMapₛₗ n φ u x` in the symmetric algebra is
`SymmetricAlgebra.mapₛₗ φ u x`. -/
@[simp]
theorem symMapₛₗ_coe {R S : Type*} [CommRing R] [CommRing S]
    {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]
    (n : ℕ) (φ : R →+* S) (u : M →ₛₗ[φ] N) (x : SymPow.symmetricPower n R M) :
    (symMapₛₗ n φ u x : SymmetricAlgebra S N) = SymmetricAlgebra.mapₛₗ φ u x := rfl

end SymPow

namespace PresheafOfModules

/-! ### The presheaf of sectionwise symmetric powers -/

section SymPowPresheaf

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The restriction map of the presheaf of sectionwise symmetric powers, as an additive map
whose target type is written as a symmetric power rather than as a restriction of scalars. -/
noncomputable def symPowRestrict (n : ℕ) (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →+
      SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y) :=
  (SymPow.symMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)).toAddMonoidHom

/-- The underlying element of `symPowRestrict n F f x` in the symmetric algebra is the image
of `x` under `SymmetricAlgebra.mapₛₗ` along the restriction map of `F`. -/
@[simp]
theorem symPowRestrict_coe (n : ℕ) (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    (symPowRestrict n F f x : SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      SymmetricAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x := rfl

/-- The presheaf of abelian groups underlying the presheaf of sectionwise symmetric powers. -/
noncomputable def symPowAb (n : ℕ) (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) :
    Cᵒᵖ ⥤ Ab.{max w a} where
  obj X := AddCommGrpCat.of
    (SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
  map f := AddCommGrpCat.ofHom (symPowRestrict n F f)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact SymmetricAlgebra.mapₛₗ_eq_self (F.restrictₛₗ (𝟙 X))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj X => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_id X))
      (fun m => F.map_id_apply X m) x
  map_comp {X _ Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact SymmetricAlgebra.mapₛₗ_eq_comp (F.restrictₛₗ f) (F.restrictₛₗ g) (F.restrictₛₗ (f ≫ g))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj Z => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_comp f g))
      (fun m => F.map_comp_apply f g m) x

/-- The sections of `symPowAb n F` over `X` form a module over `O(X)`, namely the module
`Sym^n_{O(X)}(F(X))`. -/
noncomputable instance symPowAbModule (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ) :
    Module ((O ⋙ forget₂ _ RingCat).obj X) ((symPowAb n F).obj X) :=
  inferInstanceAs
    (Module ((O ⋙ forget₂ _ RingCat).obj X)
      (SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)))

/-- The presheaf of `n`-th symmetric powers of the sections of `F`. -/
noncomputable def symPow (n : ℕ) (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat) :=
  PresheafOfModules.ofPresheaf (symPowAb n F) fun {_ _} _ r _ => Subtype.ext
    (SymmetricAlgebra.mapₛₗ_smul _ _ r _)

/-- The sections of `symPow n F` over `X` are the `n`-th symmetric power of the sections of `F` over
`X`. -/
noncomputable def symPowSections (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ) :
    (symPow n F).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) :=
  LinearEquiv.refl _ _

/-- The restriction maps of `symPow n F` are the symmetric powers of the restriction maps of
`F`, read through the sectionwise identification. -/
theorem symPowSections_map (n : ℕ) (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : (symPow n F).obj X) :
    (symPowSections n F Y ((symPow n F).map f x) :
        SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      SymmetricAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)
        (symPowSections n F X x) := rfl

/-- The restriction maps of `symPow n F` on products of degree-one generators. -/
theorem symPowSections_map_prod_ι (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (s : Fin n → F.obj X) (x : (symPow n F).obj X)
    (hx : (symPowSections n F X x :
        SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) =
      ∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (s i)) :
    (symPowSections n F Y ((symPow n F).map f x) :
        SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      ∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)
        (F.map f (s i)) := by
  rw [symPowSections_map, hx]
  exact SymmetricAlgebra.mapₛₗ_prod_ι _ _ s

end SymPowPresheaf

end PresheafOfModules

namespace SymPow

/-- Two semilinear maps out of the `n`-th symmetric power are equal if they agree on products of `n`
generators. -/
theorem ext_of_prod_ι {R S : Type*} [CommRing R] [CommRing S] {M : Type*} [AddCommGroup M]
    [Module R M] {N : Type*} [AddCommGroup N] [Module S N] {φ : R →+* S} {n : ℕ}
    {f g : SymPow.symmetricPower n R M →ₛₗ[φ] N}
    (h : ∀ s : Fin n → M,
      f ⟨∏ i : Fin n, SymmetricAlgebra.ι R M (s i), SymmetricAlgebra.prod_ι_mem R s⟩ =
        g ⟨∏ i : Fin n, SymmetricAlgebra.ι R M (s i), SymmetricAlgebra.prod_ι_mem R s⟩) :
    f = g := by
  refine LinearMap.ext_on_range (v := fun s : Fin n → M =>
    (⟨∏ i : Fin n, SymmetricAlgebra.ι R M (s i), SymmetricAlgebra.prod_ι_mem R s⟩ :
      SymPow.symmetricPower n R M)) ?_ h
  refine eq_top_iff.2 fun x _ => ?_
  have himg : (x : SymmetricAlgebra R M) ∈
      Submodule.map (SymPow.symmetricPower n R M).subtype
        (Submodule.span R (Set.range fun s : Fin n → M =>
          (⟨∏ i : Fin n, SymmetricAlgebra.ι R M (s i), SymmetricAlgebra.prod_ι_mem R s⟩ :
            SymPow.symmetricPower n R M))) := by
    rw [Submodule.map_span, ← Set.range_comp,
      show ((SymPow.symmetricPower n R M).subtype ∘ fun s : Fin n → M =>
          (⟨∏ i : Fin n, SymmetricAlgebra.ι R M (s i), SymmetricAlgebra.prod_ι_mem R s⟩ :
            SymPow.symmetricPower n R M)) =
          fun s : Fin n → M => ∏ i : Fin n, SymmetricAlgebra.ι R M (s i) from rfl,
      ← SymmetricAlgebra.symmetricPower_eq_span_prod_ι]
    exact x.2
  obtain ⟨z, hz, hzx⟩ := himg
  exact Subtype.ext hzx ▸ hz

end SymPow

namespace DCAG.GradedAlgebra

/-! ### The comparison with the degree-`n` piece of a graded algebra -/

section Comparison

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {Pc : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (A : DCAG.GradedAlgebra Pc) {F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (gen : F ⟶ Pc 1)

/-- The sections in the image of a generator `F ⟶ Pc 1` commute. -/
def GenCommutes : Prop :=
  ∀ (X : Cᵒᵖ) (x y : F.obj X),
    (A.mul 1 1).app X (gen.app X x) (gen.app X y) =
      (A.mul 1 1).app X (gen.app X y) (gen.app X x)

/-- A local section of `F`, viewed in degree one of the ungraded realization of the graded
algebra. -/
noncomputable def genLin (X : Cᵒᵖ) :
    F.obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] A.Total X where
  toFun m := A.incl 1 (gen.app X m)
  map_add' m m' := by rw [map_add, A.incl_add]
  map_smul' r m := by rw [RingHom.id_apply, map_smul, A.incl_smul]

/-- `genLin gen X m` is the degree-one element `incl 1 (gen.app X m)`. -/
@[simp]
theorem genLin_apply (X : Cᵒᵖ) (m : F.obj X) : A.genLin gen X m = A.incl 1 (gen.app X m) := rfl

/-- The images of any two sections under `genLin gen X` commute. -/
theorem genLin_mul_comm (hc : A.GenCommutes gen) (X : Cᵒᵖ) (m m' : F.obj X) :
    A.genLin gen X m * A.genLin gen X m' = A.genLin gen X m' * A.genLin gen X m := by
  rw [genLin_apply, genLin_apply, A.incl_mul_incl, A.incl_mul_incl, hc X m m']

/-- The ring homomorphism from the symmetric algebra of the sections of `F` over `X` to the
ungraded realization of the graded algebra over `X`, determined by the degree-one generator. -/
noncomputable def liftTotal (hc : A.GenCommutes gen) (X : Cᵒᵖ) :
    SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →+* A.Total X :=
  SymmetricAlgebra.liftComm (fun r x y => A.smul_mul_eq (X := X) r x y)
    (fun r x y => A.mul_smul_eq (X := X) r x y) (A.genLin gen X) (A.genLin_mul_comm gen hc X)

/-- The projection of the ungraded realization onto its degree-`i` component. -/
noncomputable def proj (X : Cᵒᵖ) (i : ℤ) :
    A.Total X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] (Pc i).obj X :=
  DirectSum.component _ ℤ (fun j => ((Pc j).obj X : Type (max w a))) i

/-- Projecting the degree-`i` inclusion of `x` onto the degree-`i` component returns `x`. -/
@[simp]
theorem proj_incl (X : Cᵒᵖ) (i : ℤ) (x : (Pc i).obj X) : A.proj X i (A.incl i x) = x := by
  change DirectSum.component _ ℤ (fun j => ((Pc j).obj X : Type (max w a))) i
    (DirectSum.of (fun j => ((Pc j).obj X : Type (max w a))) i x) = x
  rw [← DirectSum.lof_eq_of ((O ⋙ forget₂ _ RingCat).obj X)]
  exact DirectSum.component.lof_self (M := fun j => ((Pc j).obj X : Type (max w a)))
    ((O ⋙ forget₂ _ RingCat).obj X) i x

/-- The ordered product of `n` degree-one local sections of a graded algebra, as a homogeneous
section of degree `n`. -/
noncomputable def homogeneousProd (X : Cᵒᵖ) :
    (n : ℕ) → (Fin n → (Pc 1).obj X) → (Pc (n : ℤ)).obj X
  | 0, _ => A.one.eval X
  | n + 1, z =>
      (A.mul (n : ℤ) 1).app X (homogeneousProd X n fun i => z i.castSucc) (z (Fin.last n))

/-- The ordered product of degree-one sections, read in the ungraded realization, is the product of
their images. -/
theorem incl_homogeneousProd (X : Cᵒᵖ) (n : ℕ) (z : Fin n → (Pc 1).obj X) :
    A.incl (n : ℤ) (A.homogeneousProd X n z) = (List.ofFn fun i => A.incl 1 (z i)).prod := by
  induction n with
  | zero =>
      rw [List.ofFn_zero, List.prod_nil]
      exact (A.one_eq_incl X).symm
  | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        ← ih fun i => z i.castSucc]
      exact (A.incl_mul_incl (n : ℤ) 1 (A.homogeneousProd X n fun i => z i.castSucc)
        (z (Fin.last n))).symm

/-- The ordered product of degree-one sections commutes with restriction. -/
theorem homogeneousProd_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (n : ℕ) (z : Fin n → (Pc 1).obj X) :
    (Pc (n : ℤ)).map f (A.homogeneousProd X n z) =
      A.homogeneousProd Y n fun i => (Pc 1).map f (z i) := by
  induction n with
  | zero => exact PresheafOfModules.sections_property A.one f
  | succ n ih =>
      exact ((A.mul (n : ℤ) 1).naturality f _ _).trans
        (congrArg ((A.mul (n : ℤ) 1).app Y · _) (ih fun i => z i.castSucc))

/-- The map from the `n`-th symmetric power of the sections of `F` to the sections of degree `n` of
a graded algebra. It multiplies the images of the generators. -/
noncomputable def cmpSections (hc : A.GenCommutes gen) (n : ℕ) (X : Cᵒᵖ) :
    SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →ₗ[(O ⋙ forget₂ _
      RingCat).obj X] (Pc (n : ℤ)).obj X :=
  (A.proj X (n : ℤ)).comp
    (({ toFun := fun x => A.liftTotal gen hc X x
        map_add' := fun x y => map_add (A.liftTotal gen hc X) x y
        map_smul' := fun r x => SymmetricAlgebra.liftComm_smul r x } :
          SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →ₗ[(O ⋙ forget₂ _
            RingCat).obj X] A.Total X).comp
      (SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)).subtype)

/-- `cmpSections gen hc n X x` is the degree-`n` component of `liftTotal gen hc X x`. -/
theorem cmpSections_apply (hc : A.GenCommutes gen) (n : ℕ) (X : Cᵒᵖ)
    (x : SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    A.cmpSections gen hc n X x = A.proj X (n : ℤ) (A.liftTotal gen hc X x) := rfl

/-- The map `cmpSections` sends a product of generators to the product of their images. -/
theorem cmpSections_prod_ι (hc : A.GenCommutes gen) (n : ℕ) (X : Cᵒᵖ) (s : Fin n → F.obj X) :
    A.cmpSections gen hc n X
        ⟨∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (s i),
          SymmetricAlgebra.prod_ι_mem _ s⟩ =
      A.homogeneousProd X n fun i => gen.app X (s i) := by
  rw [cmpSections_apply]
  change A.proj X (n : ℤ) (A.liftTotal gen hc X
    (∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (s i))) = _
  rw [liftTotal, SymmetricAlgebra.liftComm_prod_ι]
  change A.proj X (n : ℤ) (List.ofFn fun i => A.incl 1 (gen.app X (s i))).prod = _
  rw [← A.incl_homogeneousProd X n fun i => gen.app X (s i), A.proj_incl]

/-- The comparison map on sections commutes with restriction. -/
theorem cmpSections_naturality (hc : A.GenCommutes gen) (n : ℕ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    (Pc (n : ℤ)).map f (A.cmpSections gen hc n X x) =
      A.cmpSections gen hc n Y
        (SymPow.symMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x) := by
  have key : ((Pc (n : ℤ)).restrictₛₗ f).comp (A.cmpSections gen hc n X) =
      (A.cmpSections gen hc n Y).comp
        (SymPow.symMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)) := by
    refine SymPow.ext_of_prod_ι fun s => ?_
    have himg : SymPow.symMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)
          ⟨∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (s i),
            SymmetricAlgebra.prod_ι_mem _ s⟩ =
        ⟨∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)
            (F.restrictₛₗ f (s i)), SymmetricAlgebra.prod_ι_mem _ _⟩ := by
      exact Subtype.ext (SymmetricAlgebra.mapₛₗ_prod_ι _ _ s)
    change (Pc (n : ℤ)).map f (A.cmpSections gen hc n X _) =
      A.cmpSections gen hc n Y (SymPow.symMapₛₗ n _ (F.restrictₛₗ f) _)
    rw [cmpSections_prod_ι, A.homogeneousProd_naturality f n, himg, cmpSections_prod_ι]
    exact congrArg (A.homogeneousProd Y n)
      (funext fun i => (PresheafOfModules.naturality_apply gen f (s i)).symm)
  exact DFunLike.congr_fun key x

end Comparison

end DCAG.GradedAlgebra

namespace SheafOfModules.GradedAlgebra

/-! ### The comparison for a sheaf of graded algebras -/

section Sheaf

/-- The sheaf of rings underlying a presheaf of commutative rings which happens to be a sheaf. -/
abbrev ringSheafOfIsSheaf {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (hO : Presheaf.IsSheaf J (O ⋙ forget₂ CommRingCat RingCat)) : Sheaf J RingCat.{w} :=
  ⟨O ⋙ forget₂ CommRingCat RingCat, hO⟩

end Sheaf

end SheafOfModules.GradedAlgebra
