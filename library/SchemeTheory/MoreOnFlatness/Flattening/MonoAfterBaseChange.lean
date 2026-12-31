/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/MonoAfterBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineOfModuleCategory
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.AffineBaseChangeIso.AffineSections
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Universally injective maps and base change

Let `f : X ⟶ S` be a morphism of affine schemes and `α` a homomorphism of quasi-coherent
modules on `X` whose map of global sections is universally injective over the ring of `S`.  Then the
pullback of `α` to `X ×[S] T` is a monomorphism for every `T` over `S`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.mono_of_presheafStalk_mono`: a homomorphism that is injective on
  all stalks is a monomorphism.
* `AlgebraicGeometry.mono_pullback_map_of_universallyInjective_of_isAffine`: the pullback of `α` to
  `X ×[S] T` is a monomorphism.
* `AlgebraicGeometry.shortExact_map_pullback_of_universallyInjective_of_isAffine`: a short exact
  sequence that begins with `α` stays short exact.

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 080W](https://stacks.math.columbia.edu/tag/080W)
* [Stacks Project, Tag 058K](https://stacks.math.columbia.edu/tag/058K)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.UniversalInjectivity.LocalizationCriteria

universe u

namespace AlgebraicGeometry

/-- The functor from modules to the stalks at `x`, as abelian groups, preserves finite limits and
finite colimits [Stacks, Tag 01AG]. -/
theorem Scheme.Modules.presheafStalk_preservesFiniteLimitsAndColimits
    {X : Scheme.{u}} (x : X) :
    PreservesFiniteLimits (Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) ∧
    PreservesFiniteColimits (Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by
  let A := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : A.Additive := by
    refine ⟨?_⟩
    intro F G a b
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (a + b).mapPresheaf = _
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (a.mapPresheaf + b.mapPresheaf) = _
    exact Functor.map_add _
  exact (A.exact_tfae.out 2 4).mp fun D hD =>
    (AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact _ D).mp hD x

/-- If the stalk of `F` at `x` is zero, then `x` is not in the support of `F`. -/
theorem Scheme.Modules.notMem_supp_of_presheafStalk_isZero {X : Scheme.{u}}
    (F : X.Modules) (x : X)
    (hx : IsZero ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F)) :
    x ∉ SheafOfModules.supp F := by
  intro ⟨a, ha⟩
  exact ha (AddCommGrpCat.subsingleton_of_isZero hx |>.elim a 0)

/-- The stalk of the restriction of a module to an open is the stalk of the module. -/
def pullbackOpenStalkIso {X : Scheme.{u}} (V : X.Opens) (x : V) :
    Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.toPresheaf V.toScheme ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x ≅
      Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x.val :=
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm _ ≪≫
    Scheme.Modules.restrictStalkNatIso V.ι x

/-- Isomorphic functors take the same homomorphisms to monomorphisms. -/
private theorem mono_map_of_natIso {C D : Type*} [Category C] [Category D]
    {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) {A B : C} (h : A ⟶ B) (hm : Mono (F₁.map h)) :
    Mono (F₂.map h) := by
  have key : e.inv.app A ≫ F₁.map h ≫ e.hom.app B = F₂.map h := by
    rw [e.hom.naturality h, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rw [← key]
  have : Mono (F₁.map h ≫ e.hom.app B) := mono_comp _ _
  exact mono_comp _ _

/-- A homomorphism of modules that is injective on the stalks at all points is a monomorphism. -/
theorem Scheme.Modules.mono_of_presheafStalk_mono {X : Scheme.{u}} {G F : X.Modules} (β : G ⟶ F)
    (hβ : ∀ x : X, Mono ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map β)) : Mono β := by
  have hsupp : SheafOfModules.supp (kernel β) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let A := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have : PreservesFiniteLimits A :=
      (Scheme.Modules.presheafStalk_preservesFiniteLimitsAndColimits x).1
    have : Mono (A.map β) := hβ x
    have hz : IsZero (A.obj (kernel β)) :=
      (isZero_kernel_of_mono (A.map β)).of_iso (PreservesKernel.iso A β)
    exact Scheme.Modules.notMem_supp_of_presheafStalk_isZero _ x hz hx
  exact Abelian.mono_of_kernel_ι_eq_zero _
    ((_root_.SheafOfModules.isZero_of_supp_eq_empty _ hsupp).eq_of_src _ _)

/-- A homomorphism of modules is a monomorphism if its restrictions to the members of an open cover
are. -/
private theorem mono_of_opens_cover {Y : Scheme.{u}} {G F : Y.Modules} (β : G ⟶ F)
    {ι : Type*} (V : ι → Y.Opens) (hcov : ∀ y : Y, ∃ i, y ∈ V i)
    (h : ∀ i, Mono ((Scheme.Modules.pullback (V i).ι).map β)) : Mono β := by
  apply Scheme.Modules.mono_of_presheafStalk_mono
  intro y
  obtain ⟨i, hy⟩ := hcov y
  let z : (V i) := ⟨y, hy⟩
  let B := Scheme.Modules.toPresheaf (V i).toScheme ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z
  have : PreservesFiniteLimits B :=
    (Scheme.Modules.presheafStalk_preservesFiniteLimitsAndColimits (X := (V i).toScheme) z).1
  have hpm : B.PreservesMonomorphisms :=
    CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape B
  have hm : Mono (B.map ((Scheme.Modules.pullback (V i).ι).map β)) := by
    have := h i
    exact B.map_mono _
  exact mono_map_of_natIso (pullbackOpenStalkIso (V i) z) β hm

/-- The pullback of modules along an isomorphism of schemes is faithful. -/
private instance faithful_pullback_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    (Scheme.Modules.pullback e.hom).Faithful := by
  refine Functor.Faithful.of_comp_iso (G := Scheme.Modules.pullback e.inv)
    (H := 𝟭 Y.Modules) ?_
  exact Scheme.Modules.pullbackComp e.inv e.hom ≪≫
    Scheme.Modules.pullbackCongr e.inv_hom_id ≪≫ Scheme.Modules.pullbackId Y

/-- If the pullback along an open immersion is a monomorphism, then so is the restriction to its
image. -/
private theorem mono_pullback_opensRange {Y Z : Scheme.{u}} (c : Z ⟶ Y)
    [IsOpenImmersion c] {G F : Y.Modules} (β : G ⟶ F)
    (h : Mono ((Scheme.Modules.pullback c).map β)) :
    Mono ((Scheme.Modules.pullback c.opensRange.ι).map β) := by
  have hc : c.isoOpensRange.hom ≫ c.opensRange.ι = c := by
    rw [← c.isoOpensRange_inv_comp, Iso.hom_inv_id_assoc]
  rw [← hc] at h
  have h2 := mono_map_of_natIso
    (Scheme.Modules.pullbackComp c.isoOpensRange.hom c.opensRange.ι).symm β h
  exact (Scheme.Modules.pullback c.isoOpensRange.hom).mono_of_mono_map h2

/-- The sheaf associated with an injective map of modules is a monomorphism. -/
private theorem mono_tilde_map_of_injective (R : CommRingCat.{u}) {M N : ModuleCat.{u} R}
    (b : M ⟶ N) (hb : Function.Injective b.hom) : Mono ((tilde.functor R).map b) := by
  have : Mono b := (ModuleCat.mono_iff_injective b).mpr hb
  have : PreservesLimitsOfShape WalkingCospan (tilde.functor R) :=
    PreservesFiniteLimits.preservesFiniteLimits (F := tilde.functor R) WalkingCospan
  have : (tilde.functor R).PreservesMonomorphisms :=
    CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape _
  exact (tilde.functor R).map_mono b

open scoped TensorProduct in
/-- `(A ⊗[R] R') ⊗[A] M` is `M ⊗[R] R'`. -/
private noncomputable def leftIncludeBaseChangeEquiv
    (R A R' : Type u) [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R']
    (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] :
    (A ⊗[R] R') ⊗[A] M ≃ₗ[A] M ⊗[R] R' :=
  (TensorProduct.comm A (A ⊗[R] R') M).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M R')

open scoped TensorProduct in
/-- If `b` is universally injective over `R`, then its base change to `A ⊗[R] R'` is injective. -/
private theorem injective_baseChange_of_universallyInjective
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R']
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module R M] [Module R N] [IsScalarTower R A M] [IsScalarTower R A N]
    (b : M →ₗ[A] N) (hb : _root_.UniversallyInjective (b.restrictScalars R)) :
    Function.Injective (LinearMap.baseChange (A ⊗[R] R') b) := by
  have hsq : ∀ x : (A ⊗[R] R') ⊗[A] M,
      leftIncludeBaseChangeEquiv R A R' N (LinearMap.baseChange (A ⊗[R] R') b x) =
        ((b.restrictScalars R).rTensor R') (leftIncludeBaseChangeEquiv R A R' M x) := by
    have htmul : ∀ (c : A ⊗[R] R') (m : M),
        leftIncludeBaseChangeEquiv R A R' N (LinearMap.baseChange (A ⊗[R] R') b (c ⊗ₜ m)) =
          ((b.restrictScalars R).rTensor R')
            (leftIncludeBaseChangeEquiv R A R' M (c ⊗ₜ m)) := by
      intro c m
      induction c using TensorProduct.inductionOn with
      | tmul a r => simp [leftIncludeBaseChangeEquiv]
      | add c₁ c₂ h₁ h₂ => rw [TensorProduct.add_tmul]; simp only [map_add, h₁, h₂]
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c m => exact htmul c m
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinj := hb R'
  intro x y hxy
  apply (leftIncludeBaseChangeEquiv R A R' M).injective
  apply hinj
  rw [← hsq x, ← hsq y, hxy]

/-- Let `β` be a homomorphism of quasi-coherent modules on an affine scheme.  Its pullback is a
monomorphism if that of the sheaf associated with its map of global sections is. -/
private theorem mono_pullback_map_of_mono_tilde {A : CommRingCat.{u}} {Z : Scheme.{u}}
    (h : Z ⟶ Spec A) {G' F' : (Spec A).Modules} [G'.IsQuasicoherent] [F'.IsQuasicoherent]
    (β : G' ⟶ F')
    (hm : Mono ((Scheme.Modules.pullback h).map
      ((moduleSpecΓFunctor ⋙ tilde.functor A).map β))) :
    Mono ((Scheme.Modules.pullback h).map β) := by
  have : IsIso (Scheme.Modules.fromTildeΓNatTrans.app G') :=
    (inferInstance : IsIso G'.fromTildeΓ)
  have : IsIso (Scheme.Modules.fromTildeΓNatTrans.app F') :=
    (inferInstance : IsIso F'.fromTildeΓ)
  have : IsIso ((Scheme.Modules.pullback h).map
      (Scheme.Modules.fromTildeΓNatTrans.app G')) := Functor.map_isIso _ _
  have : IsIso ((Scheme.Modules.pullback h).map
      (Scheme.Modules.fromTildeΓNatTrans.app F')) := Functor.map_isIso _ _
  have h1 : Mono ((Scheme.Modules.pullback h).map
      ((moduleSpecΓFunctor ⋙ tilde.functor A).map β) ≫
      (Scheme.Modules.pullback h).map
        (Scheme.Modules.fromTildeΓNatTrans.app F')) := mono_comp _ _
  rw [← Functor.map_comp, Scheme.Modules.fromTildeΓNatTrans.naturality β,
    Functor.map_comp] at h1
  exact ((MorphismProperty.monomorphisms _).cancel_left_of_respectsIso _ _).mp h1

/-- Injectivity of a base change does not depend on the name of the algebra structure. -/
private theorem injective_baseChange_of_algebra_eq {A C : Type u} [CommSemiring A] [Semiring C]
    {M N : Type u} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    {i j : Algebra A C} (h : i = j) (b : M →ₗ[A] N)
    (hb : letI := j; Function.Injective (LinearMap.baseChange C b)) :
    letI := i; Function.Injective (LinearMap.baseChange C b) := by
  cases h
  exact hb

open scoped TensorProduct in
/-- If `b` is universally injective over `R`, then its extension of scalars to `A ⊗[R] R'` is
injective. -/
private theorem injective_extendScalars_map_of_universallyInjective
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R']
    {M N : ModuleCat.{u} A} (b : M ⟶ N)
    (hb : _root_.UniversallyInjective
      ((ModuleCat.restrictScalars (algebraMap R A)).map b).hom) :
    Function.Injective ((ModuleCat.extendScalars
      (CommRingCat.ofHom (algebraMap A (A ⊗[R] R'))).hom).map b).hom := by
  let iM : Module R (M : Type u) := Module.compHom _ (algebraMap R A)
  let iN : Module R (N : Type u) := Module.compHom _ (algebraMap R A)
  have hM : IsScalarTower R A (M : Type u) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hN : IsScalarTower R A (N : Type u) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have key : Function.Injective (LinearMap.baseChange (A ⊗[R] R') b.hom) :=
    @injective_baseChange_of_universallyInjective R A R' _ _ _ _ _ (M : Type u) (N : Type u)
      _ _ _ _ iM iN hM hN b.hom hb
  let inst : Algebra A (A ⊗[R] R') := (algebraMap A (A ⊗[R] R')).toAlgebra
  change Function.Injective (b.hom.baseChange (A ⊗[R] R'))
  refine injective_baseChange_of_algebra_eq (i := inst) ?_ _ key
  exact Algebra.algebra_ext _ _ fun _ => rfl

open scoped TensorProduct in
/-- Let the map of sections of `α` over an affine chart `Spec A` be universally injective over `R`.
Then the pullback of `α` to `Spec (A ⊗[R] R')` is a monomorphism. -/
private theorem mono_pullback_tensorChart
    (R : Type u) [CommRing R] (A : CommRingCat.{u}) [Algebra R A] (R' : Type u) [CommRing R']
    [Algebra R R']
    {Y : Scheme.{u}} {G F : Y.Modules} (α : G ⟶ F) (u : Spec A ⟶ Y)
    [((Scheme.Modules.pullback u).obj G).IsQuasicoherent]
    [((Scheme.Modules.pullback u).obj F).IsQuasicoherent]
    (hα : _root_.UniversallyInjective
      ((ModuleCat.restrictScalars (algebraMap R A)).map
        (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u).map α))).hom) :
    Mono ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] R'))) ≫ u)).map α) := by
  refine mono_map_of_natIso (Scheme.Modules.pullbackComp
    (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] R')))) u) α ?_
  refine mono_pullback_map_of_mono_tilde _ ((Scheme.Modules.pullback u).map α) ?_
  refine mono_map_of_natIso (AlgebraicGeometry.pullbackTildeIso
    A (CommRingCat.of (A ⊗[R] R'))
    (CommRingCat.ofHom (algebraMap A (A ⊗[R] R')))).symm
    (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u).map α)) ?_
  refine mono_tilde_map_of_injective _ _ ?_
  exact injective_extendScalars_map_of_universallyInjective (R := R) (R' := R') _ hα

/-- A point of `Y` that maps into the image of the open immersion `i` is in the image of the base
change of `i`. -/
private theorem mem_range_of_isPullback {P X Y Z : Scheme.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    {i : X ⟶ Z} {k : Y ⟶ Z} (h : IsPullback p₁ p₂ i k) [IsOpenImmersion i] (y : Y)
    (hy : k y ∈ Set.range i.base) : y ∈ Set.range p₂.base := by
  have hy' : y ∈ Set.range (pullback.snd i k).base := by
    rw [IsOpenImmersion.range_pullbackSnd i k]
    exact hy
  obtain ⟨r, hr⟩ := hy'
  have he : h.isoPullback.inv ≫ p₂ = pullback.snd i k :=
    (Iso.inv_comp_eq _).2 h.isoPullback_hom_snd.symm
  refine ⟨h.isoPullback.inv r, ?_⟩
  rw [← Scheme.Hom.comp_apply, he]
  exact hr

/-- The base change of `u : U ⟶ X` to `X ×[Z] Y` is `U ×[Z] Y`. -/
private theorem exists_leftChart {X Y Z U : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (u : U ⟶ X) :
    ∃ m : pullback (u ≫ f) g ⟶ pullback f g,
      IsPullback (pullback.fst (u ≫ f) g) m u (pullback.fst f g) ∧
        m ≫ pullback.snd f g = pullback.snd (u ≫ f) g := by
  refine ⟨pullback.lift (pullback.fst (u ≫ f) g ≫ u) (pullback.snd (u ≫ f) g)
    (by rw [Category.assoc, pullback.condition]), .of_bot ?_ (pullback.lift_fst _ _ _).symm
      (.of_hasPullback f g), pullback.lift_snd _ _ _⟩
  rw [pullback.lift_snd]
  exact .of_hasPullback (u ≫ f) g

/-- The base change of `w : W ⟶ Y` to `X ×[Z] Y` is `X ×[Z] W`. -/
private theorem exists_rightChart {X Y Z W : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (w : W ⟶ Y) :
    ∃ m : pullback f (w ≫ g) ⟶ pullback f g,
      IsPullback (pullback.snd f (w ≫ g)) m w (pullback.snd f g) ∧
        m ≫ pullback.fst f g = pullback.fst f (w ≫ g) := by
  refine ⟨pullback.lift (pullback.fst f (w ≫ g)) (pullback.snd f (w ≫ g) ≫ w)
    (by rw [Category.assoc, pullback.condition]), .of_bot ?_ (pullback.lift_snd _ _ _).symm
      (IsPullback.of_hasPullback f g).flip, pullback.lift_fst _ _ _⟩
  rw [pullback.lift_fst]
  exact (IsPullback.of_hasPullback f (w ≫ g)).flip

/-- An isomorphism in front of a morphism does not change its image. -/
private theorem mem_range_comp_of_isIso {X Y Z : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (k : Y ⟶ Z)
    (z : Z) (h : z ∈ Set.range k.base) : z ∈ Set.range (e ≫ k).base := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(asIso e).inv y, ?_⟩
  have he : e ((asIso e).inv y) = y := by
    rw [← Scheme.Hom.comp_apply]
    simp
  rw [Scheme.Hom.comp_apply, he]
  exact hy

/-- Let `U`, `V` and `W` be affine opens of `X`, `S` and `T` such that `U` and `W` lie over `V`.
Every point of `X ×[S] T` over `U` and `W` lies in an open subscheme `Spec (Γ(X, U) ⊗ Γ(T, W))`. -/
private theorem exists_tensorChart
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (z : (pullback f g : Scheme.{u}))
    {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    {W : T.Opens} (hW : IsAffineOpen W) (hUV : U ≤ f ⁻¹ᵁ V) (hWV : W ≤ g ⁻¹ᵁ V)
    (hxU : pullback.fst f g z ∈ (U : Set X)) (htW : pullback.snd f g z ∈ (W : Set T)) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    letI : Algebra Γ(S, V) Γ(T, W) := (g.appLE V W hWV).hom.toAlgebra
    ∃ c : Spec (.of (TensorProduct Γ(S, V) Γ(X, U) Γ(T, W))) ⟶ pullback f g, IsOpenImmersion c ∧
      z ∈ Set.range c.base ∧ c ≫ pullback.fst f g = Spec.map (CommRingCat.ofHom
        (algebraMap Γ(X, U) (TensorProduct Γ(S, V) Γ(X, U) Γ(T, W)))) ≫ hU.fromSpec := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra Γ(S, V) Γ(T, W) := (g.appLE V W hWV).hom.toAlgebra
  have hk : IsPullback
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(X, U))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(T, W))))) (pullback.snd _ _)
      (hU.fromSpec ≫ f) (hW.fromSpec ≫ g) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV,
      ← IsAffineOpen.SpecMap_appLE_fromSpec g hV hW hWV]
    exact IsPullback.of_isLimit (pullbackIsPullbackOfCompMono _ _ hV.fromSpec)
  obtain ⟨m₁, h₁, h₁'⟩ := exists_leftChart f g hU.fromSpec
  obtain ⟨m₂, h₂, h₂'⟩ := exists_rightChart (hU.fromSpec ≫ f) g hW.fromSpec
  have := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₁ inferInstance
  have := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₂ inferInstance
  obtain ⟨z₁, hz₁⟩ := mem_range_of_isPullback h₁ z (by rwa [hU.range_fromSpec])
  obtain ⟨z₂, hz₂⟩ := mem_range_of_isPullback h₂ z₁ (by
    rwa [hW.range_fromSpec, ← h₁', Scheme.Hom.comp_apply, hz₁])
  refine ⟨(pullbackSpecIso Γ(S, V) Γ(X, U) Γ(T, W)).inv ≫ hk.isoPullback.hom ≫ m₂ ≫ m₁,
    inferInstance, mem_range_comp_of_isIso _ _ z (mem_range_comp_of_isIso _ _ z ⟨z₂, ?_⟩), ?_⟩
  · rw [Scheme.Hom.comp_apply, hz₂, hz₁]
  · rw [Category.assoc, Category.assoc, Category.assoc, ← h₁.w, reassoc_of% h₂',
      hk.isoPullback_hom_fst_assoc]
    exact pullbackSpecIso_inv_fst_assoc _ _ _ _

/-- The pullback of `α` to `X ×[S] T` is a monomorphism if its restrictions to the members of an
open cover are. -/
private theorem mono_pullback_fst_of_charts
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) {G F : X.Modules} (α : G ⟶ F)
    (hchart : ∀ z : (pullback f g : Scheme.{u}),
      ∃ (Z : Scheme.{u}) (c : Z ⟶ pullback f g), IsOpenImmersion c ∧
        z ∈ Set.range c.base ∧
        Mono ((Scheme.Modules.pullback (c ≫ pullback.fst f g)).map α)) :
    Mono ((Scheme.Modules.pullback (pullback.fst f g)).map α) := by
  choose Z c hc hzc hmono using hchart
  refine mono_of_opens_cover _ (fun z => (c z).opensRange) (fun y => ⟨y, hzc y⟩) fun z => ?_
  have := hc z
  exact mono_pullback_opensRange (c z) _
    (mono_map_of_natIso (Scheme.Modules.pullbackComp (c z) (pullback.fst f g)).symm α (hmono z))

/-- A short exact sequence stays short exact after pullback if the first map stays a monomorphism.
-/
private theorem shortExact_map_pullback_of_mono
    {X Y : Scheme.{u}} (p : X ⟶ Y) (C : ShortComplex Y.Modules) (hC : C.ShortExact)
    (hm : Mono ((Scheme.Modules.pullback p).map C.f)) :
    (C.map (Scheme.Modules.pullback p)).ShortExact := by
  obtain ⟨hex, hepi⟩ := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (Scheme.Modules.pullback p)).mp inferInstance C hC
  exact { exact := hex, mono_f := hm, epi_g := hepi }

/-- Let `f : X ⟶ S` be a morphism of affine schemes and `α` a homomorphism of quasi-coherent modules
on `X` whose map of global sections is universally injective over `Γ(S, ⊤)`.  Then the pullback of
`α` to `X ×[S] T` is a monomorphism for every `T` over `S`. -/
theorem mono_pullback_map_of_universallyInjective_of_isAffine
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) {G F : X.Modules}
    [G.IsQuasicoherent] [F.IsQuasicoherent] (α : G ⟶ F)
    (hUV : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens))
    (hα : letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ hUV).hom.toAlgebra
      _root_.UniversallyInjective
        ((ModuleCat.restrictScalars (algebraMap Γ(S, ⊤) Γ(X, ⊤))).map
          (moduleSpecΓFunctor.map
            ((Scheme.Modules.pullback (isAffineOpen_top X).fromSpec).map α))).hom)
    {T : Scheme.{u}} (g : T ⟶ S) :
    Mono ((Scheme.Modules.pullback (pullback.fst f g)).map α) := by
  refine mono_pullback_fst_of_charts f g α fun z => ?_
  obtain ⟨-, ⟨W : T.Opens, hW, rfl⟩, htW, hWV⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (show pullback.snd f g z ∈ (g ⁻¹ᵁ (⊤ : S.Opens) : Set T) from trivial)
      (g ⁻¹ᵁ (⊤ : S.Opens)).isOpen
  obtain ⟨c, hc, hzc, hcf⟩ := exists_tensorChart f g z (isAffineOpen_top S) (isAffineOpen_top X) hW
    hUV hWV trivial htW
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ hUV).hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(T, W) := (g.appLE ⊤ W hWV).hom.toAlgebra
  refine ⟨_, c, hc, hzc, ?_⟩
  rw [hcf]
  exact mono_pullback_tensorChart Γ(S, ⊤) Γ(X, ⊤) Γ(T, W) α (isAffineOpen_top X).fromSpec hα

/-- Let `f : X ⟶ S` be a morphism of affine schemes and `C` a short exact sequence of modules on `X`
whose first map is universally injective over `Γ(S, ⊤)` on global sections.  Then the pullback of
`C` to `X ×[S] T` is short exact for every `T` over `S`. -/
theorem shortExact_map_pullback_of_universallyInjective_of_isAffine
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) (C : ShortComplex X.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] (hC : C.ShortExact)
    (hUV : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens))
    (hα : letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ hUV).hom.toAlgebra
      _root_.UniversallyInjective
        ((ModuleCat.restrictScalars (algebraMap Γ(S, ⊤) Γ(X, ⊤))).map
          (moduleSpecΓFunctor.map
            ((Scheme.Modules.pullback (isAffineOpen_top X).fromSpec).map C.f))).hom)
    {T : Scheme.{u}} (g : T ⟶ S) :
    (C.map (Scheme.Modules.pullback (pullback.fst f g))).ShortExact :=
  shortExact_map_pullback_of_mono _ C hC
    (mono_pullback_map_of_universallyInjective_of_isAffine f C.f hUV hα g)

end AlgebraicGeometry
