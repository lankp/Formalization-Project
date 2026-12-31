/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/ResidueFieldHull/Matlis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.ChainConditions
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable

/-!
# Matlis duality

Let `R` be a complete Noetherian local ring and `E` an injective hull of its residue field.  The
functor `Hom_R(-, E)` is an anti-equivalence between Artinian and Noetherian `R`-modules, and on
both sides the canonical map from a module to its double dual is an isomorphism.

## Main definitions

* `Dualizing.ArtinianModules`, `Dualizing.NoetherianModules`: the categories of Artinian and of
  Noetherian modules.
* `Dualizing.residueFieldModule`: the residue field in a larger universe.
* `Dualizing.matlisBidual`, `Dualizing.matlisEvaluation`: the double dual and the canonical map to
  it.
* `Dualizing.matlisDuality`: the anti-equivalence.

## Main results

* `Dualizing.isIso_matlisEvaluation_app_iff`: the canonical map in terms of linear maps.
* `Dualizing.isIso_matlisEvaluation_of_isArtinian`,
  `Dualizing.isIso_matlisEvaluation_of_isNoetherian`: the canonical map to the double dual is an
  isomorphism.
* `Dualizing.matlisDualityFunctorIso`: the functor of the anti-equivalence is `Hom_R(-, E)`.

## Implementation notes

The modules are in a universe `max u v`, for `R` in the universe `u`.

## References

* [Stacks Project, Tag 08Z9](https://stacks.math.columbia.edu/tag/08Z9)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Dualizing

/-- An order isomorphism of the lattices of subobjects that matches two monomorphisms preserves
essentiality. -/
private lemma isEssentialMono_iff_of_orderIso
    {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroObject C] [Limits.HasPullbacks C]
    [Limits.HasZeroObject D] [Limits.HasPullbacks D]
    {A B : C} {A' B' : D} {f : A ⟶ B} {f' : A' ⟶ B'} [Mono f] [Mono f']
    (e : Subobject B ≃o Subobject B') (h : e (Subobject.mk f) = Subobject.mk f') :
    Module.IsEssentialMono f ↔ Module.IsEssentialMono f' := by
  change (∀ Q, Q ≠ ⊥ → Q ⊓ Subobject.mk f ≠ ⊥) ↔ ∀ Q, Q ≠ ⊥ → Q ⊓ Subobject.mk f' ≠ ⊥
  rw [← h]
  refine e.toEquiv.forall_congr fun Q ↦ ?_
  change _ ↔ (e Q ≠ ⊥ → e Q ⊓ e _ ≠ ⊥)
  rw [← e.map_inf, ← e.map_bot]
  simp only [Ne, e.apply_eq_iff_eq]

/-- An equivalence of categories reflects essential monomorphisms. -/
private lemma isEssentialMono_of_map_equivalence
    {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroObject C] [Limits.HasPullbacks C]
    [Limits.HasZeroObject D] [Limits.HasPullbacks D]
    (F : C ≌ D) {A B : C} (f : A ⟶ B) [Mono f]
    (hf : Module.IsEssentialMono (F.functor.map f)) :
    Module.IsEssentialMono f :=
  (isEssentialMono_iff_of_orderIso
    (Subobject.lowerEquivalence (MonoOver.congr (X := B) F)).toOrderIso rfl).mpr hf

add_to_stacks 08Z9 "the functor" CategoryTheory.linearYoneda

/-- The category of Artinian `R`-modules. -/
public abbrev ArtinianModules (R : Type u) [CommRing R] :=
  (show ObjectProperty (ModuleCat.{max u v} R) from fun M ↦ IsArtinian R M).FullSubcategory

/-- The category of Noetherian `R`-modules. -/
public abbrev NoetherianModules (R : Type u) [CommRing R] :=
  (show ObjectProperty (ModuleCat.{max u v} R) from fun M ↦ IsNoetherian R M).FullSubcategory

/-- The residue field as an `R`-module in the universe `max u v`. -/
public noncomputable def residueFieldModule (R : Type u) [CommRing R] [IsLocalRing R] :
    ModuleCat.{max u v} R :=
  (ModuleCat.uliftFunctor.{v, u} R).obj
    (ModuleCat.of R (IsLocalRing.ResidueField R))

/-- For an isomorphism `e : R ≃ S` of local rings, the residue field of `S` is that of `R`, as an
`R`-module. -/
private noncomputable def residueFieldChangeIso
    (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type (max u v)) [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) :
    residueFieldModule.{u, v} R ≅
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor.obj
        (ModuleCat.of S (IsLocalRing.ResidueField S)) := by
  let φ := IsLocalRing.ResidueField.mapEquiv e
  let l : ULift.{v} (IsLocalRing.ResidueField R) ≃ₗ[R]
      ((ModuleCat.restrictScalars (e : R →+* S)).obj
        (ModuleCat.of S (IsLocalRing.ResidueField S))) :=
    { toFun := fun x ↦ φ x.down
      invFun := fun x ↦ ULift.up (φ.symm x)
      left_inv := fun x ↦ ULift.ext (φ.symm_apply_apply x.down)
      right_inv := fun x ↦ φ.apply_symm_apply x
      map_add' := fun x y ↦ map_add φ x.down y.down
      map_smul' := fun r x ↦ map_mul φ (IsLocalRing.residue R r) x.down }
  exact LinearEquiv.toModuleIso l

/-- For an isomorphism `e : R ≃ S` of local rings, an injective hull `E` over `R` of the residue
field is one over `S`. -/
private theorem exists_isInjectiveHull_restrictScalars
    (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type (max u v)) [CommRing S] [IsLocalRing S]
    (e : R ≃+* S)
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    ∃ (i' : ModuleCat.of S (IsLocalRing.ResidueField S) ⟶
        (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E),
      ∃ (hmono : Mono i'), (letI : Mono i' := hmono; Module.IsInjectiveHull i') := by
  let F : ModuleCat.{max u v} S ≌ ModuleCat.{max u v} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let E' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E
  let α := residueFieldChangeIso R S e
  let β := F.counitIso.app E
  let j : F.functor.obj (ModuleCat.of S (IsLocalRing.ResidueField S)) ⟶ F.functor.obj E' :=
    α.inv ≫ (i ≫ β.inv)
  have : Mono j := mono_comp α.inv (i ≫ β.inv)
  have hj : Module.IsInjectiveHull j :=
    Module.IsInjectiveHull.iso_comp α.symm (i ≫ β.inv)
      (Module.IsInjectiveHull.comp_iso i hi β.symm)
  obtain ⟨i', hi'⟩ : ∃ i', F.functor.map i' = j := F.functor.map_surjective j
  have : Mono (F.functor.map i') := by
    rw [hi']
    infer_instance
  have hmono : Mono i' := F.functor.mono_of_mono_map this
  have hess : Module.IsEssentialMono (F.functor.map i') := by simpa only [hi'] using hj.2
  exact ⟨i', hmono, F.inverse.injective_obj_of_injective hi.1,
    isEssentialMono_of_map_equivalence F i' hess⟩

/-- For an isomorphism `e : R ≃ S` of rings, `End_R(E) ≃ End_S(E)`. -/
private noncomputable def endRingChangeEquiv
    (R : Type u) [CommRing R] (S : Type (max u v)) [CommRing S]
    (e : R ≃+* S) (E : ModuleCat.{max u v} R) :
    Module.End R E ≃+* Module.End S
      ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj E) := by
  let F := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let G := F.inverse
  letI : G.Full := F.full_inverse
  letI : Module S E := ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj E).isModule
  exact {
    toFun := fun f ↦ (G.map (ModuleCat.ofHom f)).hom
    invFun := fun f ↦ (G.preimage (ModuleCat.ofHom f)).hom
    left_inv := by
      intro f
      change (G.preimage (G.map (ModuleCat.ofHom f))).hom = f
      simp
    right_inv := by
      intro f
      change (G.map (G.preimage (ModuleCat.ofHom f))).hom = f
      exact congrArg ModuleCat.Hom.hom (G.map_preimage (ModuleCat.ofHom f))
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
    map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- `endRingChangeEquiv` preserves the multiplications by scalars. -/
private theorem endRingChangeEquiv_algebraMap
    (R : Type u) [CommRing R] (S : Type (max u v)) [CommRing S]
    (e : R ≃+* S) (E : ModuleCat.{max u v} R) (r : R) :
    endRingChangeEquiv R S e E (algebraMap R (Module.End R E) r) =
      algebraMap S (Module.End S
        ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj E)) (e r) := by
  ext x
  change r • x = e.symm (e r) • x
  simp

/-- A ring isomorphic to a Noetherian local ring complete at its maximal ideal is complete at its
maximal ideal. -/
private theorem isAdicComplete_maximalIdeal_of_ringEquiv
    (R : Type*) [CommRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (S : Type*) [CommRing S] [IsLocalRing S] (e : R ≃+* S) :
    IsAdicComplete (IsLocalRing.maximalIdeal S) S := by
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
  exact (IsAdicComplete.congr_ringEquiv (IsLocalRing.maximalIdeal R) e).mpr inferInstance

/-- Over a complete Noetherian local ring, the endomorphisms of an injective hull of the residue
field in the universe of the ring are the multiplications by scalars. -/
private theorem algebraMap_end_bijective_of_isAdicComplete
    (S : Type w) [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (E : Type w) [AddCommGroup E] [Module S E]
    (j : ModuleCat.of S (S ⧸ IsLocalRing.maximalIdeal S) ⟶ ModuleCat.of S E) [Mono j]
    (hj : Module.IsInjectiveHull j) :
    Function.Bijective (algebraMap S (Module.End S E)) := by
  let f := (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal S)).trans
    (endAlgEquivAdicCompletion S E j hj).symm
  have hf : ⇑f = ⇑(algebraMap S (Module.End S E)) := funext fun s ↦ f.commutes s
  rw [← hf]
  exact f.bijective

/-- Let `e : R ≃ S` be an isomorphism of Noetherian local rings with `S` complete.  The
endomorphisms of an injective hull over `R` of the residue field are multiplications by scalars. -/
private theorem algebraMap_end_bijective_of_ringEquiv
    (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type (max u v)) [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (e : R ≃+* S)
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    Function.Bijective (algebraMap R (Module.End R E)) := by
  let E' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E
  obtain ⟨i', hmono, hi'⟩ := exists_isInjectiveHull_restrictScalars R S e E i hi
  let j : ModuleCat.of S (S ⧸ IsLocalRing.maximalIdeal S) ⟶ ModuleCat.of S E' := i'
  have : Mono j := hmono
  have hS : Function.Bijective (algebraMap S (Module.End S E')) :=
    algebraMap_end_bijective_of_isAdicComplete S E' j hi'
  let a := endRingChangeEquiv R S e E
  have hfun : ⇑(algebraMap R (Module.End R E)) =
      ⇑a.symm ∘ ⇑(algebraMap S (Module.End S E')) ∘ ⇑e :=
    funext fun r ↦ (a.symm_apply_apply _).symm.trans
      (congrArg a.symm (endRingChangeEquiv_algebraMap R S e E r))
  rw [hfun]
  exact a.symm.bijective.comp (hS.comp e.bijective)

/-- Over a complete Noetherian local ring, the endomorphisms of an injective hull of the residue
field are the multiplications by scalars. -/
private theorem algebraMap_end_bijective
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    Function.Bijective (algebraMap R (Module.End R E)) := by
  let S := ULift.{v, u} R
  let e : R ≃+* S := ULift.ringEquiv.symm
  let : IsLocalRing S := RingEquiv.isLocalRing e
  let : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  let : IsAdicComplete (IsLocalRing.maximalIdeal S) S :=
    isAdicComplete_maximalIdeal_of_ringEquiv R S e
  exact algebraMap_end_bijective_of_ringEquiv R S e E i hi

/-- `Hom_R(M, E)` is Artinian for `M` finite and `E` Artinian. -/
private theorem isArtinian_hom_of_finite
    (R : Type u) [CommRing R] (M E : ModuleCat.{max u v} R)
    [Module.Finite R M] [IsArtinian R E] :
    IsArtinian R (M ⟶ E) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have hfree : IsArtinian R ((Fin n → R) →ₗ[R] E) := by
    let : IsArtinian R (Fin n → E) := inferInstance
    exact isArtinian_of_linearEquiv (Module.piEquiv (Fin n) R E)
  exact (ModuleCat.homLinearEquiv (R := R) (S := R) (M := M) (N := E)).isArtinian_iff.mpr
    (isArtinian_of_injective (LinearMap.lcomp R E f)
      (LinearMap.lcomp_injective_of_surjective f hf))

/-- For an isomorphism `e : R ≃ S` of rings, a module is Artinian over `S` if and only if it is over
`R`. -/
private theorem isArtinian_ringChange_iff
    (R : Type u) [CommRing R] (S : Type (max u v)) [CommRing S]
    (e : R ≃+* S) (M : ModuleCat.{max u v} R) :
    IsArtinian S ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj M) ↔ IsArtinian R M := by
  let M' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj M
  let l : M →ₛₗ[(e : R →+* S)] M' :=
    { toFun := id
      map_add' := by intros; rfl
      map_smul' := by
        intro r x
        change r • x = e.symm (e r) • x
        simp }
  have hl : Function.Bijective l := ⟨fun _ _ h ↦ h, fun y ↦ ⟨y, rfl⟩⟩
  exact (LinearMap.isArtinian_iff_of_bijective l hl).symm

/-- An injective hull of the residue field of a Noetherian local ring is Artinian. -/
private theorem isArtinian_hull
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) : IsArtinian R E := by
  let S := ULift.{v, u} R
  let e : R ≃+* S := ULift.ringEquiv.symm
  let : IsLocalRing S := RingEquiv.isLocalRing e
  let : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  let E' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E
  obtain ⟨i', hmono, hi'⟩ := exists_isInjectiveHull_restrictScalars R S e E i hi
  have : Mono i' := hmono
  have hE' : IsArtinian S E' := isArtinian_of_isInjectiveHull_residueField S E' i' hi'
  exact (isArtinian_ringChange_iff R S e E).mp hE'

/-- `Hom_R(M, E)` is Artinian for `M` Noetherian. -/
private theorem isArtinian_hom_of_isNoetherian
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (E M : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) [IsNoetherian R M] :
    IsArtinian R (M ⟶ E) := by
  have : Module.Finite R M :=
    (isNoetherian_iff_module_finite R M).mp inferInstance
  have : IsArtinian R E := isArtinian_hull R E i hi
  exact isArtinian_hom_of_finite R M E

/-- For `E` injective, restriction of linear maps to `E` along an injective map is surjective. -/
private lemma lcomp_surjective_of_injective (R : Type*) [CommRing R]
    (E : Type w) [AddCommGroup E] [Module R E] [Module.Injective R E]
    {M N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) : Function.Surjective (LinearMap.lcomp R E f) := by
  intro g
  obtain ⟨h, hh⟩ := Module.Injective.out f hf g
  exact ⟨h, LinearMap.ext hh⟩

/-- `Hom_R(M, E)` is Noetherian for `M` a submodule of a finite power of `E`, if `E` is injective
and `End_R(E)` is Noetherian. -/
private theorem isNoetherian_hom_of_injective_pi
    (R : Type u) [CommRing R] (M E : ModuleCat.{max u v} R)
    [Module.Injective R E] [IsNoetherian R (Module.End R E)]
    (n : ℕ) (f : M →ₗ[R] (Fin n → E)) (hf : Function.Injective f) :
    IsNoetherian R (M ⟶ E) := by
  have hfree : IsNoetherian R ((Fin n → E) →ₗ[R] E) := by
    have : IsNoetherian R (Fin n → Module.End R E) := inferInstance
    exact isNoetherian_of_linearEquiv
      (LinearMap.lsum R (fun _ : Fin n ↦ E) R)
  have hhom : IsNoetherian R (M →ₗ[R] E) :=
    isNoetherian_of_surjective (LinearMap.lcomp R E f)
      (LinearMap.range_eq_top.mpr (lcomp_surjective_of_injective R E f hf))
  exact (ModuleCat.homLinearEquiv (R := R) (S := R) (M := M) (N := E))
    |>.isNoetherian_iff.mpr hhom

/-- `Hom_R(M, E)` is Noetherian for `M` Artinian, if `End_R(E)` is Noetherian and the modules are in
the universe of the ring. -/
private theorem isNoetherian_hom_of_isArtinian_of_isNoetherian_end
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M E : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] [IsArtinian R M]
    [IsNoetherian R (Module.End R E)]
    (i : IsLocalRing.ResidueField R →ₗ[R] E)
    [Mono (ModuleCat.ofHom i)]
    (hi : Module.IsInjectiveHull (ModuleCat.ofHom i)) :
    IsNoetherian R (M →ₗ[R] E) := by
  have hparts := (isArtinian_iff_powerTorsion_and_finiteSocle R M).mp
    (inferInstance : IsArtinian R M)
  obtain ⟨n, m, f, g, hf, hfg⟩ :=
    (powerTorsion_and_finiteSocle_iff_exists_finite_copresentation
      R M E i hi).mp hparts
  have : CategoryTheory.Injective (ModuleCat.of R E) := hi.1
  have : Module.Injective R E := Module.injective_module_of_injective_object R E
  have h : IsNoetherian R (ModuleCat.of R M ⟶ ModuleCat.of R E) :=
    isNoetherian_hom_of_injective_pi R
      (ModuleCat.of R M) (ModuleCat.of R E) n f hf
  exact (ModuleCat.homLinearEquiv (R := R) (S := R)
    (M := ModuleCat.of R M) (N := ModuleCat.of R E)).isNoetherian_iff.mp h

/-- For an isomorphism `e : R ≃ S` of rings, the map `Hom_R(M, E) → Hom_S(M, E)`. -/
private noncomputable def homRingChangeMap
    (R : Type u) [CommRing R] (S : Type (max u v)) [CommRing S]
    (e : R ≃+* S) (M E : ModuleCat.{max u v} R) :
    (M ⟶ E) →ₛₗ[(e : R →+* S)]
      ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj M ⟶
        (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E) := by
  let F := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let G := F.inverse
  exact {
    toFun := fun f ↦ G.map f
    map_add' := by
      intro f g
      ext x
      rfl
    map_smul' := by
      intro r f
      ext x
      change r • f x = e.symm (e r) • f x
      simp }

/-- `homRingChangeMap` is bijective. -/
private theorem homRingChangeMap_bijective
    (R : Type u) [CommRing R] (S : Type (max u v)) [CommRing S]
    (e : R ≃+* S) (M E : ModuleCat.{max u v} R) :
    Function.Bijective (homRingChangeMap R S e M E) := by
  let F := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let G := F.inverse
  let : G.Full := F.full_inverse
  exact ⟨fun _ _ h ↦ G.map_injective h, fun f ↦ ⟨G.preimage f, G.map_preimage f⟩⟩

/-- For an isomorphism `e : R ≃ S` with `R` complete, `End_S(E)` is Noetherian over `S`. -/
private theorem isNoetherian_end_ringChange
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (S : Type (max u v)) [CommRing S] [IsNoetherianRing S]
    (e : R ≃+* S) (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    IsNoetherian S (Module.End S
      ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj E)) := by
  let E' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E
  let a := endRingChangeEquiv R S e E
  have hsurj : Function.Surjective (algebraMap S (Module.End S E')) := by
    intro g
    obtain ⟨r, hr⟩ := (algebraMap_end_bijective R E i hi).2 (a.symm g)
    refine ⟨e r, ?_⟩
    rw [← endRingChangeEquiv_algebraMap R S e E r]
    simpa using congrArg a hr
  exact isNoetherian_of_surjective (Algebra.linearMap S (Module.End S E'))
    (LinearMap.range_eq_top.mpr hsurj)

/-- For an isomorphism `e : R ≃ S` with `R` complete and `M` Artinian, `Hom_S(M, E)` is Noetherian
over `S`. -/
private theorem isNoetherian_hom_ringChange
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (S : Type (max u v)) [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (e : R ≃+* S)
    (E M : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) [IsArtinian R M] :
    IsNoetherian S ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj M ⟶
      (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E) := by
  let M' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj M
  let E' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E
  have : IsArtinian S M' := (isArtinian_ringChange_iff R S e M).mpr inferInstance
  have : IsNoetherian S (Module.End S E') := isNoetherian_end_ringChange R S e E i hi
  obtain ⟨i', hmono, hi'⟩ := exists_isInjectiveHull_restrictScalars R S e E i hi
  let j : IsLocalRing.ResidueField S →ₗ[S] E' := i'.hom
  have : Mono (ModuleCat.ofHom j) := hmono
  exact (ModuleCat.homLinearEquiv (S := S) (M := M') (N := E')).isNoetherian_iff.mpr
    (isNoetherian_hom_of_isArtinian_of_isNoetherian_end S M' E' j hi')

/-- Over a complete Noetherian local ring, `Hom_R(M, E)` is Noetherian for `M` Artinian. -/
private theorem isNoetherian_hom_of_isArtinian
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E M : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) [IsArtinian R M] :
    IsNoetherian R (M ⟶ E) := by
  let S := ULift.{v, u} R
  let e : R ≃+* S := ULift.ringEquiv.symm
  let : IsLocalRing S := RingEquiv.isLocalRing e
  let : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  exact (LinearMap.isNoetherian_iff_of_bijective
    (homRingChangeMap R S e M E) (homRingChangeMap_bijective R S e M E)).mpr
      (isNoetherian_hom_ringChange R S e E M i hi)

/-- The functor `Hom_R(Hom_R(-, E), E)`. -/
public def matlisBidual (R : Type u) [CommRing R] (E : ModuleCat.{max u v} R) :
    ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} R where
  obj M := ModuleCat.of R (ModuleCat.of R (M ⟶ E) ⟶ E)
  map {M N} f := ModuleCat.ofHom
    { toFun := fun phi ↦ ModuleCat.ofHom
        { toFun := fun g ↦ phi (f ≫ g)
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  map_id M := by
    ext phi g
    rfl
  map_comp f g := by
    ext phi h
    rfl

/-- The canonical natural map `M → Hom_R(Hom_R(M, E), E)`, `m ↦ (f ↦ f m)`. -/
public def matlisEvaluation (R : Type u) [CommRing R] (E : ModuleCat.{max u v} R) :
    𝟭 (ModuleCat.{max u v} R) ⟶ matlisBidual R E where
  app M := ModuleCat.ofHom
    { toFun := fun m ↦ ModuleCat.ofHom
        { toFun := fun f ↦ f m
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  naturality M N f := by
    ext m
    rfl

/-- The value of `matlisEvaluation`. -/
public lemma matlisEvaluation_app_apply (R : Type u) [CommRing R]
    (E M : ModuleCat.{max u v} R) (m : M) (f : M ⟶ E) :
    ModuleCat.Hom.hom
      (show ModuleCat.of R (M ⟶ E) ⟶ E from (matlisEvaluation R E).app M m) f = f m :=
  rfl

/-! ### The evaluation map on linear maps -/

/-- Let `q` be bijective with `q ∘ f = g`.  Then `f` is bijective if and only if `g` is. -/
public theorem _root_.Function.Bijective.iff_of_comp_eq {α β γ : Type*} {f : α → β} {g : α → γ}
    {q : β → γ} (hq : Function.Bijective q) (h : ∀ a, q (f a) = g a) :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [show g = q ∘ f from funext fun a ↦ (h a).symm, hq.of_comp_iff']

/-- The evaluation map `M → Hom_R(Hom_R(M, E), E)`. -/
private abbrev evalLinear (R : Type*) [CommRing R] (E : Type*) [AddCommGroup E] [Module R E]
    (M : Type*) [AddCommGroup M] [Module R M] : M →ₗ[R] ((M →ₗ[R] E) →ₗ[R] E) :=
  LinearMap.applyₗ

/-- `M → Hom_R(Hom_R(M, E), E)` is natural in `M`. -/
private lemma lcomp_lcomp_evalLinear (R : Type*) [CommRing R] (E : Type*) [AddCommGroup E]
    [Module R E] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : M) :
    LinearMap.lcomp R E (LinearMap.lcomp R E f) (evalLinear R E M x) = evalLinear R E N (f x) := by
  ext φ
  rfl

/-- The canonical map from `M` to its double Matlis dual is an isomorphism if and only if the
evaluation map `M → Hom_R(Hom_R(M, E), E)` is bijective. -/
public theorem isIso_matlisEvaluation_app_iff (R : Type u) [CommRing R]
    (E M : ModuleCat.{max u v} R) :
    IsIso ((matlisEvaluation R E).app M) ↔
      Function.Bijective (LinearMap.applyₗ : M →ₗ[R] ((M →ₗ[R] E) →ₗ[R] E)) := by
  let p : (M →ₗ[R] E) ≃ₗ[R] (M ⟶ E) := ModuleCat.homLinearEquiv.symm
  let q : ((M →ₗ[R] E) →ₗ[R] E) ≃ₗ[R] (ModuleCat.of R (M ⟶ E) ⟶ E) :=
    (LinearEquiv.arrowCongr p (LinearEquiv.refl R E)).trans
      (ModuleCat.homLinearEquiv (M := ModuleCat.of R (M ⟶ E)) (N := E) (S := R)).symm
  have hq (m : M) : q (evalLinear R E M m) = (matlisEvaluation R E).app M m := by
    ext f
    rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (q.bijective.iff_of_comp_eq hq).symm

/-- For `E` injective, surjectivity of the evaluation map passes to quotients. -/
private theorem evalLinear_surjective_of_surjective
    (R : Type*) [CommRing R]
    (E : Type w) [AddCommGroup E] [Module R E] [Module.Injective R E]
    (F M : Type w) [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M]
    (f : F →ₗ[R] M) (hf : Function.Surjective f)
    (hF : Function.Surjective (evalLinear R E F)) :
    Function.Surjective (evalLinear R E M) := by
  intro b
  obtain ⟨c, rfl⟩ := lcomp_surjective_of_injective R E (LinearMap.lcomp R E f)
    (LinearMap.lcomp_injective_of_surjective f hf) b
  obtain ⟨a, rfl⟩ := hF c
  exact ⟨f a, (lcomp_lcomp_evalLinear R E f a).symm⟩

/-- For `E` injective, bijectivity of the evaluation map passes from `F` to a quotient of `F` whose
kernel has a surjective evaluation map. -/
private theorem evalLinear_bijective_of_surjective
    (R : Type*) [CommRing R]
    (E : Type w) [AddCommGroup E] [Module R E] [Module.Injective R E]
    (F M : Type w) [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M]
    (f : F →ₗ[R] M) (hf : Function.Surjective f)
    (hF : Function.Bijective (evalLinear R E F))
    (hK : Function.Surjective (evalLinear R E f.ker)) :
    Function.Bijective (evalLinear R E M) := by
  refine ⟨?_, evalLinear_surjective_of_surjective R E F M f hf hF.2⟩
  let df : (M →ₗ[R] E) →ₗ[R] (F →ₗ[R] E) := LinearMap.lcomp R E f
  let dk : (F →ₗ[R] E) →ₗ[R] (f.ker →ₗ[R] E) := LinearMap.lcomp R E f.ker.subtype
  have hdk : Function.Surjective dk :=
    lcomp_surjective_of_injective R E f.ker.subtype (Submodule.subtype_injective _)
  have hex : Function.Exact (LinearMap.lcomp R E dk) (LinearMap.lcomp R E df) :=
    LinearMap.exact_lcomp_of_exact_of_surjective E
      (LinearMap.exact_lcomp_of_exact_of_surjective E (LinearMap.exact_subtype_ker_map f) hf) hdk
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨a, rfl⟩ := hf z
  obtain ⟨b, hb⟩ := (hex _).mp ((lcomp_lcomp_evalLinear R E f a).trans hz)
  obtain ⟨k, rfl⟩ := hK b
  rw [← hF.1 ((lcomp_lcomp_evalLinear R E f.ker.subtype k).symm.trans hb)]
  exact k.property

/-- Bijectivity of the evaluation map is invariant under linear equivalences. -/
private theorem evalLinear_bijective_of_linearEquiv
    (R : Type*) [CommRing R]
    (E : Type*) [AddCommGroup E] [Module R E]
    (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    (hN : Function.Bijective (evalLinear R E N)) :
    Function.Bijective (evalLinear R E M) := by
  let q : ((M →ₗ[R] E) →ₗ[R] E) ≃ₗ[R] ((N →ₗ[R] E) →ₗ[R] E) :=
    LinearEquiv.congrLeft E R (LinearEquiv.congrLeft E R e)
  refine (q.bijective.iff_of_comp_eq (g := evalLinear R E N ∘ e) fun m ↦ ?_).mpr
    (hN.comp e.bijective)
  ext g
  rfl

/-- If the endomorphisms of `E` are the multiplications by the elements of `R`, then the evaluation
map of `R` is bijective. -/
private theorem evalLinear_bijective_self
    (R : Type*) [CommRing R]
    (E : Type*) [AddCommGroup E] [Module R E]
    (hE : Function.Bijective (algebraMap R (Module.End R E))) :
    Function.Bijective (evalLinear R E R) := by
  let q : ((R →ₗ[R] E) →ₗ[R] E) ≃ₗ[R] (E →ₗ[R] E) :=
    LinearEquiv.congrLeft E R (LinearMap.ringLmapEquivSelf R R E)
  refine (q.bijective.iff_of_comp_eq (g := algebraMap R (Module.End R E)) fun r ↦ ?_).mpr hE
  ext x
  rfl

/-- If the endomorphisms of `E` are the multiplications by the elements of `R`, then the evaluation
map of `E` is bijective. -/
private theorem evalLinear_bijective_hull
    (R : Type*) [CommRing R]
    (E : Type*) [AddCommGroup E] [Module R E]
    (hE : Function.Bijective (algebraMap R (Module.End R E))) :
    Function.Bijective (evalLinear R E E) := by
  constructor
  · intro x y h
    exact LinearMap.congr_fun h LinearMap.id
  · intro f
    refine ⟨f LinearMap.id, ?_⟩
    ext g
    obtain ⟨r, rfl⟩ := hE.2 g
    rw [Module.algebraMap_end_eq_smul_id]
    simp

/-- Bijectivity of the evaluation map passes to products. -/
private theorem evalLinear_bijective_prod
    (R : Type*) [CommRing R]
    (E : Type*) [AddCommGroup E] [Module R E]
    (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hM : Function.Bijective (evalLinear R E M))
    (hN : Function.Bijective (evalLinear R E N)) :
    Function.Bijective (evalLinear R E (M × N)) := by
  let de : ((M →ₗ[R] E) × (N →ₗ[R] E)) ≃ₗ[R] ((M × N) →ₗ[R] E) :=
    LinearMap.coprodEquiv R
  let q : (((M × N) →ₗ[R] E) →ₗ[R] E) ≃ₗ[R]
      (((M →ₗ[R] E) →ₗ[R] E) × ((N →ₗ[R] E) →ₗ[R] E)) :=
    (LinearEquiv.congrLeft E R de.symm).trans (LinearMap.coprodEquiv R).symm
  refine (q.bijective.iff_of_comp_eq
    (g := Prod.map (evalLinear R E M) (evalLinear R E N)) fun x ↦ ?_).mpr (hM.prodMap hN)
  apply Prod.ext <;> ext f <;> simp [q, de, LinearMap.coprodEquiv]

/-- Bijectivity of the evaluation map passes to finite powers. -/
private theorem evalLinear_bijective_finPi
    (R : Type*) [CommRing R]
    (E A : Type*) [AddCommGroup E] [Module R E]
    [AddCommGroup A] [Module R A]
    (hA : Function.Bijective (evalLinear R E A)) (n : ℕ) :
    Function.Bijective (evalLinear R E (Fin n → A)) := by
  induction n with
  | zero =>
      refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun φ ↦ ⟨0, ?_⟩⟩
      ext f
      rw [Subsingleton.elim f 0, map_zero, map_zero]
  | succ n ih =>
      exact evalLinear_bijective_of_linearEquiv R E _ _
        (Fin.consLinearEquiv R (fun _ : Fin (n + 1) ↦ A)).symm
        (evalLinear_bijective_prod R E _ _ hA ih)

/-- For `E` injective, the functor `Hom_R(-, E)` is exact. -/
private theorem dual_exact_of_exact
    (R : Type*) [CommRing R]
    (E : Type w) [AddCommGroup E] [Module R E] [Module.Injective R E]
    (M₁ M₂ M₃ : Type w)
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (h : Function.Exact f g) :
    Function.Exact (LinearMap.lcomp R E g) (LinearMap.lcomp R E f) := by
  have hex : Function.Exact f g.rangeRestrict := fun y ↦
    ⟨fun hy ↦ (h y).mp (congrArg Subtype.val hy), fun hy ↦ Subtype.ext ((h y).mpr hy)⟩
  have hleft : Function.Exact (LinearMap.lcomp R E g.rangeRestrict) (LinearMap.lcomp R E f) :=
    LinearMap.exact_lcomp_of_exact_of_surjective E hex g.surjective_rangeRestrict
  have hcomp (ξ : M₃ →ₗ[R] E) : LinearMap.lcomp R E g ξ =
      LinearMap.lcomp R E g.rangeRestrict (LinearMap.lcomp R E g.range.subtype ξ) := by
    ext y
    rfl
  intro φ
  constructor
  · intro hφ
    obtain ⟨ψ, rfl⟩ := (hleft φ).mp hφ
    obtain ⟨ξ, rfl⟩ := lcomp_surjective_of_injective R E g.range.subtype
      (Submodule.subtype_injective _) ψ
    exact ⟨ξ, hcomp ξ⟩
  · rintro ⟨ξ, rfl⟩
    rw [hcomp]
    exact (hleft _).mpr ⟨_, rfl⟩

/-- For `E` injective, bijectivity of the evaluation map passes to kernels. -/
private theorem evalLinear_bijective_ker
    (R : Type*) [CommRing R]
    (E : Type w) [AddCommGroup E] [Module R E] [Module.Injective R E]
    (F G : Type w) [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]
    (g : F →ₗ[R] G)
    (hF : Function.Bijective (evalLinear R E F))
    (hG : Function.Bijective (evalLinear R E G)) :
    Function.Bijective (evalLinear R E g.ker) := by
  let dg : (G →ₗ[R] E) →ₗ[R] (F →ₗ[R] E) := LinearMap.lcomp R E g
  let dk : (F →ₗ[R] E) →ₗ[R] (g.ker →ₗ[R] E) := LinearMap.lcomp R E g.ker.subtype
  have hdk : Function.Surjective dk :=
    lcomp_surjective_of_injective R E g.ker.subtype (Submodule.subtype_injective _)
  have hex : Function.Exact (LinearMap.lcomp R E dk) (LinearMap.lcomp R E dg) :=
    LinearMap.exact_lcomp_of_exact_of_surjective E
      (dual_exact_of_exact R E _ _ _ g.ker.subtype g (LinearMap.exact_subtype_ker_map g)) hdk
  have hnat := lcomp_lcomp_evalLinear R E g.ker.subtype
  constructor
  · intro x y hxy
    apply Subtype.val_injective
    apply hF.1
    exact (hnat x).symm.trans ((congrArg (LinearMap.lcomp R E dk) hxy).trans (hnat y))
  · intro α
    obtain ⟨z, hz⟩ := hF.2 (LinearMap.lcomp R E dk α)
    have hgz : g z = 0 := by
      apply hG.1
      rw [← lcomp_lcomp_evalLinear, hz, map_zero]
      exact (hex _).mpr ⟨α, rfl⟩
    exact ⟨⟨z, hgz⟩, LinearMap.lcomp_injective_of_surjective dk hdk ((hnat ⟨z, hgz⟩).trans hz)⟩

/-! ### The evaluation map over a complete Noetherian local ring -/

/-- A finite module is a quotient of a finite power of `R`, in the universe `max u v`. -/
private theorem exists_finFree_surjection
    (R : Type u) [CommRing R]
    (M : Type (max u v)) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ n : ℕ, ∃ f : (Fin n → ULift.{v} R) →ₗ[R] M,
      Function.Surjective f := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let e : (Fin n → ULift.{v} R) ≃ₗ[R] (Fin n → R) :=
    LinearEquiv.piCongrRight (fun _ ↦ (ULift.moduleEquiv : ULift.{v} R ≃ₗ[R] R))
  exact ⟨n, f.comp e.toLinearMap, hf.comp e.surjective⟩

/-- The evaluation map of a Noetherian module is bijective. -/
private theorem evalLinear_bijective_of_isNoetherian
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i)
    (M : Type (max u v)) [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    Function.Bijective (evalLinear R E M) := by
  have : CategoryTheory.Injective E := hi.1
  have : Module.Injective R E := Module.injective_module_of_injective_object R E
  have : Module.Finite R M :=
    (isNoetherian_iff_module_finite R M).mp inferInstance
  obtain ⟨n, f, hf⟩ := exists_finFree_surjection R M
  have : IsNoetherian R (ULift.{v} R) :=
    isNoetherian_of_linearEquiv (ULift.moduleEquiv : ULift.{v} R ≃ₗ[R] R).symm
  have : IsNoetherian R (Fin n → ULift.{v} R) := inferInstance
  have : IsNoetherian R f.ker := inferInstance
  have : Module.Finite R f.ker :=
    (isNoetherian_iff_module_finite R f.ker).mp inferInstance
  obtain ⟨m, g, hg⟩ := exists_finFree_surjection R f.ker
  have hF (k : ℕ) : Function.Bijective (evalLinear R E (Fin k → ULift.{v} R)) :=
    evalLinear_bijective_finPi R E _
      (evalLinear_bijective_of_linearEquiv R E _ _ ULift.moduleEquiv
        (evalLinear_bijective_self R E (algebraMap_end_bijective R E i hi))) k
  have hK : Function.Surjective (evalLinear R E f.ker) :=
    evalLinear_surjective_of_surjective R E _ _ g hg
      (hF m).2
  exact evalLinear_bijective_of_surjective R E _ _ f hf (hF n) hK

/-- Let `e : R ≃ S` be an isomorphism of Noetherian local rings.  An Artinian module `M` has a
copresentation `0 → M → E^n → E^m` over `S`. -/
private theorem exists_finCopresentation_restrictScalars
    (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type (max u v)) [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (e : R ≃+* S)
    (E M : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) [IsArtinian R M] :
    ∃ (n m : ℕ)
      (f : (ModuleCat.restrictScalars (e.symm : S →+* R)).obj M →ₗ[S]
        (Fin n → (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E))
      (g : (Fin n → (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E) →ₗ[S]
        (Fin m → (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E)),
      Function.Injective f ∧ Function.Exact f g := by
  let M' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj M
  let E' := (ModuleCat.restrictScalars (e.symm : S →+* R)).obj E
  have : IsArtinian S M' := (isArtinian_ringChange_iff R S e M).mpr inferInstance
  obtain ⟨i', hmono, hi'⟩ := exists_isInjectiveHull_restrictScalars R S e E i hi
  let j : IsLocalRing.ResidueField S →ₗ[S] E' := i'.hom
  have : Mono (ModuleCat.ofHom j) := hmono
  exact (powerTorsion_and_finiteSocle_iff_exists_finite_copresentation S M' E' j hi').mp
    ((isArtinian_iff_powerTorsion_and_finiteSocle S M').mp inferInstance)

/-- An Artinian module `M` over a Noetherian local ring has a copresentation `0 → M → E^n → E^m`. -/
private theorem exists_finCopresentation
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (E M : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) [IsArtinian R M] :
    ∃ (n m : ℕ) (f : M →ₗ[R] (Fin n → E))
      (g : (Fin n → E) →ₗ[R] (Fin m → E)),
      Function.Injective f ∧ Function.Exact f g := by
  let S := ULift.{v, u} R
  let e : R ≃+* S := ULift.ringEquiv.symm
  let : IsLocalRing S := RingEquiv.isLocalRing e
  let : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  obtain ⟨n, m, f', g', hf', hfg'⟩ := exists_finCopresentation_restrictScalars R S e E M i hi
  let f : M →ₗ[R] (Fin n → E) :=
    { toFun := f'
      map_add' := f'.map_add
      map_smul' := by
        intro r x
        have h : f' (e.symm (e r) • x) = e.symm (e r) • (show Fin n → E from f' x) :=
          f'.map_smul (e r) x
        rwa [e.symm_apply_apply] at h }
  let g : (Fin n → E) →ₗ[R] (Fin m → E) :=
    { toFun := g'
      map_add' := g'.map_add
      map_smul' := by
        intro r x
        have h : g' (e.symm (e r) • x) = e.symm (e r) • (show Fin m → E from g' x) :=
          g'.map_smul (e r) x
        rwa [e.symm_apply_apply] at h }
  exact ⟨n, m, f, g, hf', hfg'⟩

/-- The evaluation map of an Artinian module is bijective. -/
private theorem evalLinear_bijective_of_isArtinian
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i)
    (M : ModuleCat.{max u v} R) [IsArtinian R M] :
    Function.Bijective (evalLinear R E M) := by
  obtain ⟨n, m, f, g, hf, hfg⟩ := exists_finCopresentation R E M i hi
  have : CategoryTheory.Injective E := hi.1
  have : Module.Injective R E := Module.injective_module_of_injective_object R E
  let k : M →ₗ[R] g.ker := f.codRestrict g.ker (fun x ↦ hfg.apply_apply_eq_zero x)
  have hk : Function.Bijective k := by
    refine ⟨fun x y h ↦ hf (congrArg Subtype.val h), fun z ↦ ?_⟩
    obtain ⟨x, hx⟩ := (hfg z.val).mp z.property
    exact ⟨x, Subtype.ext hx⟩
  have hE := evalLinear_bijective_hull R E (algebraMap_end_bijective R E i hi)
  exact evalLinear_bijective_of_linearEquiv R E _ _ (LinearEquiv.ofBijective k hk)
    (evalLinear_bijective_ker R E _ _ g (evalLinear_bijective_finPi R E E hE n)
      (evalLinear_bijective_finPi R E E hE m))

/-! ### Matlis duality -/

/-- **[Stacks, Tag 08Z9], biduality of Artinian modules.**  The canonical map from an Artinian
module to its double Matlis dual is an isomorphism. -/
@[stacks 08Z9 "biduality, Artinian modules"]
public theorem isIso_matlisEvaluation_of_isArtinian
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E M : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) [IsArtinian R M] :
    IsIso ((matlisEvaluation R E).app M) :=
  (isIso_matlisEvaluation_app_iff R E M).mpr (evalLinear_bijective_of_isArtinian R E i hi M)

/-- **[Stacks, Tag 08Z9], biduality of Noetherian modules.**  The canonical map from a Noetherian
module to its double Matlis dual is an isomorphism. -/
@[stacks 08Z9 "biduality, Noetherian modules"]
public theorem isIso_matlisEvaluation_of_isNoetherian
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E M : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) [IsNoetherian R M] :
    IsIso ((matlisEvaluation R E).app M) :=
  (isIso_matlisEvaluation_app_iff R E M).mpr (evalLinear_bijective_of_isNoetherian R E i hi M)

/-- The functor `Hom_R(-, E)` from Artinian to Noetherian modules. -/
public noncomputable def matlisForward
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    (ArtinianModules.{u, v} R)ᵒᵖ ⥤ NoetherianModules.{u, v} R :=
  (show ObjectProperty (ModuleCat.{max u v} R) from
    fun M ↦ IsNoetherian R M).lift
    ((ObjectProperty.ι (fun M : ModuleCat.{max u v} R ↦ IsArtinian R M)).op ⋙
      (linearYoneda R (ModuleCat.{max u v} R)).obj E)
    (by
      intro X
      change IsNoetherian R (X.unop.obj ⟶ E)
      let : IsArtinian R X.unop.obj := X.unop.property
      exact isNoetherian_hom_of_isArtinian R E X.unop.obj i hi)

/-- The functor `Hom_R(-, E)` from Noetherian to Artinian modules. -/
public noncomputable def matlisBackward
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    NoetherianModules.{u, v} R ⥤ (ArtinianModules.{u, v} R)ᵒᵖ :=
  opOp (NoetherianModules.{u, v} R) ⋙
    ((show ObjectProperty (ModuleCat.{max u v} R) from
      fun M ↦ IsArtinian R M).lift
      ((ObjectProperty.ι (fun M : ModuleCat.{max u v} R ↦ IsNoetherian R M)).op ⋙
        (linearYoneda R (ModuleCat.{max u v} R)).obj E)
      (by
        intro X
        change IsArtinian R (X.unop.obj ⟶ E)
        let : IsNoetherian R X.unop.obj := X.unop.property
        exact isArtinian_hom_of_isNoetherian R E X.unop.obj i hi)).op

/-- The inverse of `matlisEvaluation` is natural. -/
private theorem matlisEvaluation_inv_naturality
    (R : Type u) [CommRing R]
    (E M N : ModuleCat.{max u v} R)
    [IsIso ((matlisEvaluation R E).app M)]
    [IsIso ((matlisEvaluation R E).app N)]
    (f : M ⟶ N) :
    (matlisBidual R E).map f ≫ inv ((matlisEvaluation R E).app N) =
      inv ((matlisEvaluation R E).app M) ≫ f := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  ext m
  rfl

/-- The composite of `matlisBackward` and `matlisForward` is the identity functor. -/
public noncomputable def matlisCounitIso
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    matlisBackward R E i hi ⋙ matlisForward R E i hi ≅
      𝟭 (NoetherianModules.{u, v} R) :=
  NatIso.ofComponents
    (fun X ↦ by
      letI : IsNoetherian R X.obj := X.property
      letI : IsIso ((matlisEvaluation R E).app X.obj) :=
        isIso_matlisEvaluation_of_isNoetherian R E X.obj i hi
      exact (show ObjectProperty (ModuleCat.{max u v} R) from
        fun M ↦ IsNoetherian R M).isoMk
          (asIso ((matlisEvaluation R E).app X.obj)).symm)
    (by
      intro X Y f
      let : IsNoetherian R X.obj := X.property
      let : IsNoetherian R Y.obj := Y.property
      let : IsIso ((matlisEvaluation R E).app X.obj) :=
        isIso_matlisEvaluation_of_isNoetherian R E X.obj i hi
      let : IsIso ((matlisEvaluation R E).app Y.obj) :=
        isIso_matlisEvaluation_of_isNoetherian R E Y.obj i hi
      apply ObjectProperty.hom_ext
      change (matlisBidual R E).map f.hom ≫ inv ((matlisEvaluation R E).app Y.obj) =
        inv ((matlisEvaluation R E).app X.obj) ≫ f.hom
      exact matlisEvaluation_inv_naturality R E X.obj Y.obj f.hom)

/-- The composite of `matlisForward` and `matlisBackward` is the identity functor. -/
public noncomputable def matlisUnitIso
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    𝟭 ((ArtinianModules.{u, v} R)ᵒᵖ) ≅
      matlisForward R E i hi ⋙ matlisBackward R E i hi :=
  NatIso.ofComponents
    (fun X ↦ by
      letI : IsArtinian R X.unop.obj := X.unop.property
      letI : IsIso ((matlisEvaluation R E).app X.unop.obj) :=
        isIso_matlisEvaluation_of_isArtinian R E X.unop.obj i hi
      let e : X.unop.obj ≅ (matlisBidual R E).obj X.unop.obj :=
        asIso ((matlisEvaluation R E).app X.unop.obj)
      let e' : X.unop ≅
          ((matlisForward R E i hi ⋙ matlisBackward R E i hi).obj X).unop :=
        (show ObjectProperty (ModuleCat.{max u v} R) from
          fun M ↦ IsArtinian R M).isoMk e
      exact e'.symm.op)
    (by
      intro X Y f
      let : IsArtinian R X.unop.obj := X.unop.property
      let : IsArtinian R Y.unop.obj := Y.unop.property
      let : IsIso ((matlisEvaluation R E).app X.unop.obj) :=
        isIso_matlisEvaluation_of_isArtinian R E X.unop.obj i hi
      let : IsIso ((matlisEvaluation R E).app Y.unop.obj) :=
        isIso_matlisEvaluation_of_isArtinian R E Y.unop.obj i hi
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      change inv ((matlisEvaluation R E).app Y.unop.obj) ≫ f.unop.hom =
        (matlisBidual R E).map f.unop.hom ≫
          inv ((matlisEvaluation R E).app X.unop.obj)
      exact (matlisEvaluation_inv_naturality R E Y.unop.obj X.unop.obj f.unop.hom).symm)

/-- **Matlis duality** ([Stacks, Tag 08Z9]): over a complete Noetherian local ring, `Hom_R(-, E)` is
an anti-equivalence between Artinian and Noetherian modules.  See also [SGA 2, IV 5.1]. -/
@[stacks 08Z9 "the anti-equivalence"]
public noncomputable def matlisDuality
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    (ArtinianModules.{u, v} R)ᵒᵖ ≌ NoetherianModules.{u, v} R :=
  CategoryTheory.Equivalence.mk (matlisForward R E i hi) (matlisBackward R E i hi)
    (matlisUnitIso R E i hi) (matlisCounitIso R E i hi)

/-- The functor of `matlisDuality` is `Hom_R(-, E)`. -/
@[stacks 08Z9 "the functor of the anti-equivalence"]
public noncomputable def matlisDualityFunctorIso
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (E : ModuleCat.{max u v} R)
    (i : residueFieldModule.{u, v} R ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    (matlisDuality R E i hi).functor ⋙
        ObjectProperty.ι (fun M : ModuleCat.{max u v} R ↦ IsNoetherian R M) ≅
      (ObjectProperty.ι (fun M : ModuleCat.{max u v} R ↦ IsArtinian R M)).op ⋙
        (linearYoneda R (ModuleCat.{max u v} R)).obj E :=
  Iso.refl _

end Dualizing
