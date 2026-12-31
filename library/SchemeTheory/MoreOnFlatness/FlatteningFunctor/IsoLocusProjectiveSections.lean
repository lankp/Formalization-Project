/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/IsoLocusProjectiveSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MoreOnFlatness.Flattening.VanishingAfterBaseChange
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.AffineTestReduction
public import SchemeTheory.PropertiesOfSchemes.AffineSections
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# The isomorphism locus of a surjection with projective sections

Let `f : X ⟶ S` be a morphism of affine schemes and `u : F ⟶ G` a surjection of
quasi-coherent modules on `X`, such that the global sections of `F` are projective over the
functions of `S`.

## Main results

* `DCAG.Flatness.isomorphismFunctor_representableBy_closedImmersion_of_projective_sections`: the
  functor of the schemes over `S` to which the base change of `u` is an isomorphism is represented
  by a closed subscheme of `S`.
* `AlgebraicGeometry.exists_ideal_isIso_pullback_iff`: let `φ` be a surjection of quasi-coherent
  modules on `Spec A` and the sections of its source projective. There is an ideal `I` of `A` such
  that the base change of `φ` to `Spec B` is an isomorphism if and only if `I B = 0`.
* `DCAG.Flatness.ModuleMapBaseChangeSituation.isoFactorizationCriterion_of_specTests`: the
  isomorphism locus is tested on spectra of rings.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 05PE](https://stacks.math.columbia.edu/tag/05PE)
* [Stacks Project, Tag 05PF](https://stacks.math.columbia.edu/tag/05PF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace CategoryTheory

/-- Let `α : L ⟶ R` be a natural transformation, invertible at the source and the target of `φ`.
Then `L φ` is an isomorphism if and only if `R φ` is. -/
theorem isIso_map_iff_of_isIso_app {C E : Type*} [Category C] [Category E] {L R : C ⥤ E}
    (α : L ⟶ R) {M N : C} (φ : M ⟶ N) (hM : IsIso (α.app M)) (hN : IsIso (α.app N)) :
    IsIso (L.map φ) ↔ IsIso (R.map φ) := by
  rw [← isIso_comp_right_iff _ (α.app N), α.naturality, isIso_comp_left_iff]

end CategoryTheory

namespace AlgebraicGeometry

/-- In a cartesian square with `f` affine, the inverse image under `g` of the direct image of a
homomorphism of quasi-coherent modules is an isomorphism if and only if the direct image of its
inverse image is. -/
theorem isIso_pullback_pushforward_iff {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (hw : IsPullback g' f' f g) [IsAffineHom f] {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) :
    IsIso ((Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward f).map φ)) ↔
      IsIso ((Scheme.Modules.pushforward f').map ((Scheme.Modules.pullback g').map φ)) :=
  isIso_map_iff_of_isIso_app (DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hw.w)
    φ (DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom hw F)
    (DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom hw G)

/-- An epimorphism of quasi-coherent modules on an affine scheme `Spec A` is an epimorphism on
global sections. -/
theorem epi_moduleSpecΓ_map {A : CommRingCat.{u}} {F G : (Spec A).Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) [Epi φ] :
    Epi (moduleSpecΓFunctor.map φ) := by
  have : IsIso ((tilde.adjunction (R := A)).counit.app F) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  have : IsIso ((tilde.adjunction (R := A)).counit.app G) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent G
  have heq : (tilde.functor A).map (moduleSpecΓFunctor.map φ) =
      (tilde.adjunction (R := A)).counit.app F ≫ φ ≫
        inv ((tilde.adjunction (R := A)).counit.app G) := by
    rw [← cancel_mono ((tilde.adjunction (R := A)).counit.app G)]
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Functor.comp_map,
      Functor.id_map] using (tilde.adjunction (R := A)).counit.naturality φ
  have : Epi ((tilde.functor A).map (moduleSpecΓFunctor.map φ)) := by
    rw [heq]; infer_instance
  exact (tilde.functor A).epi_of_epi_map inferInstance

/-- A homomorphism of quasi-coherent modules on `Spec A` is an isomorphism if and only if it is one
on global sections. -/
theorem isIso_iff_isIso_moduleSpecΓ_map {A : CommRingCat.{u}} {F G : (Spec A).Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) :
    IsIso φ ↔ IsIso (moduleSpecΓFunctor.map φ) :=
  (isIso_map_iff_of_isIso_app (tilde.adjunction (R := A)).counit φ
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent G)).symm.trans
    (isIso_iff_of_reflects_iso _ (tilde.functor A))

/-- The inverse image of a homomorphism of quasi-coherent modules on `Spec A` is an isomorphism if
and only if the inverse image of the homomorphism associated to its global sections is. -/
theorem isIso_pullback_iff_isIso_pullback_tilde_sections {A : CommRingCat.{u}} {T : Scheme.{u}}
    (q : T ⟶ Spec A) {F G : (Spec A).Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]
    (φ : F ⟶ G) :
    IsIso ((Scheme.Modules.pullback q).map φ) ↔
      IsIso ((Scheme.Modules.pullback q).map
        ((tilde.functor A).map (moduleSpecΓFunctor.map φ))) := by
  have : IsIso ((tilde.adjunction (R := A)).counit.app F) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  have : IsIso ((tilde.adjunction (R := A)).counit.app G) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent G
  exact (isIso_map_iff_of_isIso_app
    (Functor.whiskerRight (tilde.adjunction (R := A)).counit (Scheme.Modules.pullback q)) φ
    (Functor.map_isIso _ _) (Functor.map_isIso _ _)).symm

/-- The inverse image under `Spec B ⟶ Spec A` of the homomorphism associated to `v` is an
isomorphism if and only if the extension of scalars of `v` to `B` is. -/
theorem isIso_tilde_pullback_iff_isIso_extendScalars {A B : CommRingCat.{u}} (φ : A ⟶ B)
    {M N : ModuleCat.{u} A} (v : M ⟶ N) :
    IsIso ((Scheme.Modules.pullback (Spec.map φ)).map ((tilde.functor A).map v)) ↔
      IsIso ((ModuleCat.extendScalars φ.hom).map v) :=
  (NatIso.isIso_map_iff (pullbackTildeIso A B φ) v).trans
    (isIso_iff_of_reflects_iso _ (tilde.functor B))

/-- Let `v : M ⟶ N` be a surjection of `A`-modules with `M` projective.  There is an ideal `I` of
`A` such that for every `A ⟶ B` the inverse image on `Spec B` of the homomorphism associated to `v`
is an isomorphism if and only if `I B = 0`. -/
theorem exists_ideal_isIso_tilde_pullback_iff (A : CommRingCat.{u}) (M N : ModuleCat.{u} A)
    (v : M ⟶ N) (hv : Function.Surjective v.hom) [Module.Projective A M] :
    ∃ I : Ideal A, ∀ (B : CommRingCat.{u}) (φ : A ⟶ B),
      IsIso ((Scheme.Modules.pullback (Spec.map φ)).map ((tilde.functor A).map v)) ↔
        Ideal.map φ.hom I = ⊥ := by
  obtain ⟨I, hI⟩ := Module.exists_ideal_bijective_rTensor_iff_map_eq_bot A M N v.hom hv
  refine ⟨I, fun B φ ↦ ?_⟩
  let _ : Algebra A B := φ.hom.toAlgebra
  rw [isIso_tilde_pullback_iff_isIso_extendScalars, ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (v.hom.lTensor B) ↔ _
  rw [LinearMap.lTensor_bij_iff_rTensor_bij]
  exact hI B

/-- Let `φ : F ⟶ G` be a homomorphism of quasi-coherent modules on `Spec A`, surjective on global
sections, with the global sections of `F` projective.  There is an ideal `I` of `A` such that for
every `A ⟶ B` the inverse image of `φ` on `Spec B` is an isomorphism if and only if `I B = 0`. -/
theorem exists_ideal_isIso_pullback_iff (A : CommRingCat.{u}) {F G : (Spec A).Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G)
    (hφ : Function.Surjective (moduleSpecΓFunctor.map φ).hom)
    [Module.Projective A (moduleSpecΓFunctor.obj F)] :
    ∃ I : Ideal A, ∀ (B : CommRingCat.{u}) (ψ : A ⟶ B),
      IsIso ((Scheme.Modules.pullback (Spec.map ψ)).map φ) ↔ Ideal.map ψ.hom I = ⊥ := by
  obtain ⟨I, hI⟩ := exists_ideal_isIso_tilde_pullback_iff A (moduleSpecΓFunctor.obj F)
    (moduleSpecΓFunctor.obj G) (moduleSpecΓFunctor.map φ) hφ
  refine ⟨I, fun B ψ ↦ ?_⟩
  rw [isIso_pullback_iff_isIso_pullback_tilde_sections]
  exact hI B ψ

/-- The direct image under the isomorphism of an affine scheme with the spectrum of its functions is
an equivalence. -/
private theorem isEquivalence_pushforward_isoSpec (X : Scheme.{u}) [IsAffine X] :
    (Scheme.Modules.pushforward X.isoSpec.hom).IsEquivalence :=
  (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardEquivOfIso X.isoSpec).isEquivalence_functor

/-- A homomorphism of quasi-coherent modules on an affine scheme is an isomorphism if and only if it
is one on global sections. -/
theorem isIso_iff_isIso_appTop_of_isAffine {X : Scheme.{u}} [IsAffine X] {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) : IsIso φ ↔ IsIso (φ.app ⊤) := by
  have := isEquivalence_pushforward_isoSpec X
  rw [← isIso_iff_of_reflects_iso φ (Scheme.Modules.pushforward X.isoSpec.hom),
    isIso_iff_isIso_moduleSpecΓ_map, ConcreteCategory.isIso_iff_bijective,
    ConcreteCategory.isIso_iff_bijective]
  rfl

/-- An epimorphism of quasi-coherent modules on an affine scheme is an epimorphism on global
sections. -/
theorem epi_appTop_of_isAffine {X : Scheme.{u}} [IsAffine X] {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) [Epi φ] : Epi (φ.app ⊤) := by
  have := isEquivalence_pushforward_isoSpec X
  have := epi_moduleSpecΓ_map ((Scheme.Modules.pushforward X.isoSpec.hom).map φ)
  rw [AddCommGrpCat.epi_iff_surjective]
  exact (ModuleCat.epi_iff_surjective
    (moduleSpecΓFunctor.map ((Scheme.Modules.pushforward X.isoSpec.hom).map φ))).mp inferInstance

/-- A homomorphism of quasi-coherent modules on an affine scheme is an isomorphism if and only if
its direct image under a morphism of schemes is. -/
theorem isIso_iff_isIso_pushforward_of_isAffine {X S : Scheme.{u}} [IsAffine X] (f : X ⟶ S)
    {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) :
    IsIso φ ↔ IsIso ((Scheme.Modules.pushforward f).map φ) := by
  refine ⟨fun h ↦ Functor.map_isIso _ _, fun h ↦ ?_⟩
  refine (isIso_iff_isIso_appTop_of_isAffine φ).mpr ?_
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.mp h ⊤

end AlgebraicGeometry

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

variable (D : ModuleMapBaseChangeSituation.{u})

/-- Let `i : Z ⟶ S` be a monomorphism.  If the base change of `u` to the spectrum of a ring over `S`
is an isomorphism exactly when the spectrum maps to `Z`, then this holds for all schemes over `S`.
-/
theorem isoFactorizationCriterion_of_specTests {Z : Scheme.{u}} (i : Z ⟶ D.S) (hi : Mono i)
    (h : ∀ (B : CommRingCat.{u}) (q : Spec B ⟶ D.S),
      D.IsIsomorphismAfterBaseChange (Over.mk q) ↔ ∃ g : Spec B ⟶ Z, g ≫ i = q) :
    D.IsoFactorizationCriterion i := by
  refine D.isoFactorizationCriterion_of_affineTests i hi fun T hT ↦ ?_
  have := hT
  set q : Spec Γ(T.left, ⊤) ⟶ D.S := T.left.isoSpec.inv ≫ T.hom with hq
  have he : (Over.isoMk T.left.isoSpec (by simp [hq]) : T ≅ Over.mk q).hom.left =
      T.left.isoSpec.hom := rfl
  set e : T ≅ Over.mk q := Over.isoMk T.left.isoSpec (by simp [hq]) with hedef
  rw [show D.IsIsomorphismAfterBaseChange T ↔ D.IsIsomorphismAfterBaseChange (Over.mk q) from
      ⟨D.isIsomorphismAfterBaseChange_of_hom e.inv,
        D.isIsomorphismAfterBaseChange_of_hom e.hom⟩,
    h]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨T.left.isoSpec.hom ≫ g, ?_⟩, fun ⟨g, hg⟩ ↦
    ⟨T.left.isoSpec.inv ≫ g, ?_⟩⟩
  · rw [Category.assoc, hg, hq, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · rw [Category.assoc, hg, hq]

/-- Let `X` be affine and `S ≅ Spec A`.  The base change of `u` to `Spec B` is an isomorphism if and
only if the inverse image on `Spec B` of the direct image of `u` on `Spec A` is. -/
theorem isIsomorphismAfterBaseChange_iff_pullback_pushforward [IsAffine D.X] [IsAffine D.S]
    (A : CommRingCat.{u}) (e : D.S ≅ Spec A) (B : CommRingCat.{u}) (φ : A ⟶ B) :
    D.IsIsomorphismAfterBaseChange (Over.mk (Spec.map φ ≫ e.inv)) ↔
      IsIso ((Scheme.Modules.pullback (Spec.map φ)).map
        ((Scheme.Modules.pushforward (D.f ≫ e.hom)).map D.hom)) := by
  have hs : IsPullback (pullback.fst D.f (Spec.map φ ≫ e.inv))
      (pullback.snd D.f (Spec.map φ ≫ e.inv)) (D.f ≫ e.hom) (Spec.map φ) :=
    (IsPullback.of_hasPullback D.f (Spec.map φ ≫ e.inv)).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) e (by simp) (by simp) (by simp) (by simp)
  exact (isIso_iff_isIso_pushforward_of_isAffine (pullback.snd D.f (Spec.map φ ≫ e.inv))
    ((Scheme.Modules.pullback (pullback.fst D.f (Spec.map φ ≫ e.inv))).map D.hom)).trans
      (isIso_pullback_pushforward_iff hs D.hom).symm

/-- The morphism `Spec B ⟶ Spec A` factors through `Spec (A ⧸ I)` if and only if `I B = 0`. -/
theorem spec_quotient_exists_comp_eq_iff {A B : CommRingCat.{u}} (φ : A ⟶ B) (I : Ideal A) :
    (∃ g : Spec B ⟶ Spec (CommRingCat.of (A ⧸ I)),
        g ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = Spec.map φ) ↔
      Ideal.map φ.hom I = ⊥ := by
  rw [Ideal.map_eq_bot_iff_le_ker]
  constructor
  · rintro ⟨g, hg⟩ a ha
    have heq : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage g = φ :=
      Spec.map_injective (by simpa using hg)
    subst heq
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · intro hle
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I φ.hom hle)),
      (Spec.map_comp _ _).symm⟩

/-- Let `S ≅ Spec A` and `I` an ideal of `A` such that the base change of `u` to `Spec B` is an
isomorphism if and only if `I B = 0`.  Then the isomorphism functor of `u` is represented by a
closed subscheme of `S`. -/
theorem exists_closedImmersion_representableBy_of_specIdealCriterion
    (A : CommRingCat.{u}) (e : D.S ≅ Spec A) (I : Ideal A)
    (h : ∀ (B : CommRingCat.{u}) (φ : A ⟶ B),
      D.IsIsomorphismAfterBaseChange (Over.mk (Spec.map φ ≫ e.inv)) ↔ Ideal.map φ.hom I = ⊥) :
    ∃ W : Over D.S, IsClosedImmersion W.hom ∧
      Nonempty (D.isomorphismFunctor.RepresentableBy W) := by
  let q : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion (q ≫ e.inv) := IsClosedImmersion.comp _ _
  refine ⟨Over.mk (q ≫ e.inv), inferInstanceAs (IsClosedImmersion (q ≫ e.inv)),
    ⟨D.representableByOfIsoFactorizationCriterion
    (q ≫ e.inv) inferInstance (D.isoFactorizationCriterion_of_specTests (q ≫ e.inv)
      inferInstance fun B r ↦ ?_)⟩⟩
  have hr : Spec.map (Spec.preimage (r ≫ e.hom)) ≫ e.inv = r := by simp
  rw [← hr, h B (Spec.preimage (r ≫ e.hom)),
    ← spec_quotient_exists_comp_eq_iff (Spec.preimage (r ≫ e.hom)) I]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
  · rw [← Category.assoc, hg]
  · exact (cancel_mono e.inv).mp (by rw [Category.assoc]; exact hg)

/-- Let `u` be a surjection, `X` affine and `S ≅ Spec A`.  If the global sections of the direct
image of `F` on `Spec A` are projective, then the isomorphism functor of `u` is represented by a
closed subscheme of `S`.  See also [SGA, 3 VIB 6.2.3]. -/
theorem exists_closedImmersion_representableBy_of_projective_pushforward [IsAffine D.X]
    [IsAffine D.S] [Epi D.hom] (A : CommRingCat.{u}) (e : D.S ≅ Spec A)
    [Module.Projective A (moduleSpecΓFunctor.obj
      ((Scheme.Modules.pushforward (D.f ≫ e.hom)).obj D.F))] :
    ∃ W : Over D.S, IsClosedImmersion W.hom ∧
      Nonempty (D.isomorphismFunctor.RepresentableBy W) := by
  have hsurj : Function.Surjective (moduleSpecΓFunctor.map
      ((Scheme.Modules.pushforward (D.f ≫ e.hom)).map D.hom)).hom := by
    exact (AddCommGrpCat.epi_iff_surjective _).mp (epi_appTop_of_isAffine D.hom)
  obtain ⟨I, hI⟩ := exists_ideal_isIso_pullback_iff A
    ((Scheme.Modules.pushforward (D.f ≫ e.hom)).map D.hom) hsurj
  refine D.exists_closedImmersion_representableBy_of_specIdealCriterion A e I fun B φ ↦ ?_
  exact (D.isIsomorphismAfterBaseChange_iff_pullback_pushforward A e B φ).trans (hI B φ)

end DCAG.Flatness.ModuleMapBaseChangeSituation

namespace AlgebraicGeometry

/-- Let `S` be affine.  If the global sections of `F` are projective over the functions of `S`, then
so are the global sections of the direct image of `F` on the spectrum of the functions of `S`. -/
theorem projective_moduleSpecΓ_pushforward {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (F : X.Modules)
    (h : letI : Module Γ(S, ⊤) Γ(F, ⊤) := Module.compHom Γ(F, ⊤) f.appTop.hom
      Module.Projective Γ(S, ⊤) Γ(F, ⊤)) :
    Module.Projective Γ(S, ⊤) (moduleSpecΓFunctor.obj
      ((Scheme.Modules.pushforward (f ≫ S.isoSpec.hom)).obj F)) := by
  let _ : Module Γ(S, ⊤) Γ(F, ⊤) := Module.compHom Γ(F, ⊤) f.appTop.hom
  let _ := h
  let v : Γ(F, ⊤) ≃ₗ[Γ(S, ⊤)] moduleSpecΓFunctor.obj
      ((Scheme.Modules.pushforward (f ≫ S.isoSpec.hom)).obj F) :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro a m
        change f.appTop.hom a • m =
          (((Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ (f ≫ S.isoSpec.hom).appTop).hom a) • m
        simp [Scheme.isoSpec, Scheme.toSpecΓ_appTop] }
  exact Module.Projective.of_equiv v

end AlgebraicGeometry

namespace DCAG.Flatness

/-- Let `u : F ⟶ G` be a surjection of quasi-coherent modules on an affine scheme over an affine
base `S`, with the global sections of `F` projective over the functions of `S`.  The functor of the
schemes over `S` to which the base change of `u` is an isomorphism is represented by a closed
subscheme of `S`.  See also [SGA, 3 VIB 6.2.3], [SGA, 3 VIII 6.4]. -/
theorem isomorphismFunctor_representableBy_closedImmersion_of_projective_sections
    (D : ModuleMapBaseChangeSituation.{u}) [IsAffine D.X] [IsAffine D.S] [Epi D.hom]
    (hproj : letI : Module Γ(D.S, ⊤) Γ(D.F, ⊤) := Module.compHom Γ(D.F, ⊤) D.f.appTop.hom
      Module.Projective Γ(D.S, ⊤) Γ(D.F, ⊤)) :
    ∃ W : Over D.S, IsClosedImmersion W.hom ∧
      Nonempty (D.isomorphismFunctor.RepresentableBy W) :=
  have := projective_moduleSpecΓ_pushforward D.f D.F hproj
  D.exists_closedImmersion_representableBy_of_projective_pushforward Γ(D.S, ⊤) D.S.isoSpec

end DCAG.Flatness
