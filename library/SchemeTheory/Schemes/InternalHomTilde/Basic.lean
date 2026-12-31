/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomTilde/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.Tags.StacksAttribute

/-!
# Global sections of the internal hom of two associated sheaves

Let `M` and `N` be modules over a commutative ring `R`.  The global sections of the internal hom of
`M^~` and `N^~` on `Spec R` are `Hom_R(M, N)`; the internal hom is given by the structure
`AlgebraicGeometry.SheafHom`.

## Main definitions

* `AlgebraicGeometry.sheafHomTildeΓLinearEquiv`: this isomorphism;
  `AlgebraicGeometry.sheafHomTildeΓEquiv` is the additive one.
* `AlgebraicGeometry.fullyFaithfulTildeOverTop`: `M ↦ M^~` followed by the restriction to the open
  `⊤` is fully faithful.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Pullback of sheaves of modules along an isomorphism of schemes is an equivalence. -/
theorem isEquivalence_modulesPullback_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    (Scheme.Modules.pullback e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (Scheme.Modules.pullback e.inv)
    ((Scheme.Modules.pullbackComp e.inv e.hom ≪≫
      Scheme.Modules.pullbackCongr e.inv_hom_id ≪≫
      Scheme.Modules.pullbackId Y).symm)
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫
      Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫
      Scheme.Modules.pullbackId X)

/-- Restriction of sheaves of modules to the largest open subscheme is fully faithful. -/
def fullyFaithfulOverFunctorTop {X : Scheme.{u}} :
    (SheafOfModules.overFunctor X.ringCatSheaf (⊤ : X.Opens)).FullyFaithful := by
  have hRestr : (Scheme.Modules.restrictFunctor X.topIso.hom).FullyFaithful := by
    have hPullback : (Scheme.Modules.pullback X.topIso.hom).FullyFaithful := by
      let : (Scheme.Modules.pullback X.topIso.hom).IsEquivalence :=
        isEquivalence_modulesPullback_of_iso X.topIso
      exact {
        preimage := (Scheme.Modules.pullback X.topIso.hom).preimage
        map_preimage := fun f ↦ (Scheme.Modules.pullback X.topIso.hom).map_preimage f
        preimage_map := fun f ↦ (Scheme.Modules.pullback X.topIso.hom).preimage_map f }
    exact Functor.FullyFaithful.ofIso hPullback
      (Scheme.Modules.restrictFunctorIsoPullback X.topIso.hom).symm
  have hComposite :
      (SheafOfModules.overFunctor X.ringCatSheaf (⊤ : X.Opens) ⋙
        (Scheme.Modules.overEquiv (⊤ : X.Opens)).functor).FullyFaithful :=
    Functor.FullyFaithful.ofIso hRestr
      (Scheme.Modules.overFunctorEquiv (⊤ : X.Opens)).symm
  have : (Scheme.Modules.overEquiv (⊤ : X.Opens)).functor.Faithful := inferInstance
  exact Functor.FullyFaithful.ofCompFaithful
    (G := (Scheme.Modules.overEquiv (⊤ : X.Opens)).functor) hComposite

/-- The associated-sheaf functor of `Spec R`, followed by restriction to the largest open,
is fully faithful. -/
def fullyFaithfulTildeOverTop (R : CommRingCat.{u}) :
    (tilde.functor R ⋙
      SheafOfModules.overFunctor (structureSheaf (Spec.structureSheaf R))
        (⊤ : Opens (PrimeSpectrum.Top R))).FullyFaithful := by
  change (tilde.functor R ⋙
    SheafOfModules.overFunctor (Spec R).ringCatSheaf (⊤ : (Spec R).Opens)).FullyFaithful
  exact (tilde.fullyFaithfulFunctor).comp (fullyFaithfulOverFunctorTop (X := Spec R))

/-- The associated-sheaf functor followed by restriction to the largest open is additive on
morphisms. -/
theorem tildeOverTop_map_add (R : CommRingCat.{u})
    {M N : ModuleCat.{u} R} (f g : M ⟶ N) :
    (tilde.functor R ⋙
      SheafOfModules.overFunctor (structureSheaf (Spec.structureSheaf R))
        (⊤ : Opens (PrimeSpectrum.Top R))).map (f + g) =
      (tilde.functor R ⋙
        SheafOfModules.overFunctor (structureSheaf (Spec.structureSheaf R))
          (⊤ : Opens (PrimeSpectrum.Top R))).map f +
      (tilde.functor R ⋙
        SheafOfModules.overFunctor (structureSheaf (Spec.structureSheaf R))
          (⊤ : Opens (PrimeSpectrum.Top R))).map g := by
  change (SheafOfModules.overFunctor (structureSheaf (Spec.structureSheaf R))
    (⊤ : Opens (PrimeSpectrum.Top R))).map (tilde.map (f + g)) = _
  rw [tilde.map_add]
  ext U x
  rfl

/-- The global sections of the internal hom of `M^~` and `N^~` are the `R`-linear maps `M ⟶ N`, as
an additive group. -/
def sheafHomTildeΓEquiv
    (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    (H : SheafHom (Spec.structureSheaf R) (tilde M) (tilde N)) :
    H.obj.val.obj (op (⊤ : Opens (PrimeSpectrum.Top R))) ≃+
      ModuleCat.of R (M ⟶ N) := by
  let T := tilde.functor R ⋙ SheafOfModules.overFunctor
    (structureSheaf (Spec.structureSheaf R)) (⊤ : Opens (PrimeSpectrum.Top R))
  let F := fullyFaithfulTildeOverTop R
  refine
    { toFun := fun s ↦ F.preimage (H.sectionsEquiv ⊤ s)
      invFun := fun f ↦ (H.sectionsEquiv ⊤).symm (T.map f)
      left_inv := fun s ↦ (H.sectionsEquiv ⊤).injective <|
        ((H.sectionsEquiv ⊤).apply_symm_apply (T.map (F.preimage (H.sectionsEquiv ⊤ s)))).trans
          (F.map_preimage (H.sectionsEquiv ⊤ s))
      right_inv := fun f ↦
        (congrArg F.preimage ((H.sectionsEquiv ⊤).apply_symm_apply (T.map f))).trans
          (F.preimage_map f)
      map_add' := fun s t ↦ F.map_injective <|
        (F.map_preimage _).trans <|
          ((H.sectionsEquiv ⊤).map_add s t).trans <|
          (congrArg₂ (· + ·) (F.map_preimage _).symm (F.map_preimage _).symm).trans
            (tildeOverTop_map_add R _ _).symm }

/-- The comparison map `M_y ⟶ N_y` on localizations induced by an `R`-linear map `g : M ⟶ N`
is `R`-linear in `g`: scaling `g` by `r` scales the induced map by the image of `r` in the
localization of `R`. -/
lemma localizationsComapFun_smul {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (r : R) (g : M →ₗ[R] N) (y : PrimeSpectrum.Top R)
    (z : LocalizedModule y.asIdeal.primeCompl M) :
    (LocalizedModule.mk r 1 : LocalizedModule y.asIdeal.primeCompl R) •
        StructureSheaf.Localizations.comapFun (σ := RingHom.id R) g y z =
      StructureSheaf.Localizations.comapFun (σ := RingHom.id R) (r • g) y z := by
  induction z using LocalizedModule.induction_on with
  | h a b =>
    have h1 : StructureSheaf.Localizations.comapFun (σ := RingHom.id R) g y
          (LocalizedModule.mk a b) = LocalizedModule.mk (g a) b :=
      StructureSheaf.Localizations.comapFun_mk g y a b
    have h2 : StructureSheaf.Localizations.comapFun (σ := RingHom.id R) (r • g) y
          (LocalizedModule.mk a b) = LocalizedModule.mk (r • g a) b :=
      StructureSheaf.Localizations.comapFun_mk (r • g) y a b
    refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
    rw [← LocalizedModule.smul'_mk]
    simp

/-- The value at a prime of the section over an open that an element `r` of `R` defines. -/
private theorem presheaf_map_ΓSpecIso_inv_apply {R : CommRingCat.{u}} (r : R) (W : (Spec R).Opens)
    (y : W) :
    Subtype.val (p := _) (((Spec R).presheaf.map W.leTop.op) ((Scheme.ΓSpecIso R).inv r)) y =
      LocalizedModule.mk r 1 := by
  change ((structureSheafInType R R).1.map (homOfLE le_top).op
    (StructureSheaf.const r 1 ⊤ (by simp))).1 y = _
  have hW : W ≤ ⊤ := le_top
  exact (congrArg (fun s ↦ s.1 y) (StructureSheaf.res_const (M := R) r 1 ⊤ _ W
    (hW.trans (PrimeSpectrum.basicOpen_one (R := R)).ge) (homOfLE hW).op)).trans
    (StructureSheaf.const_apply _ _ _ _ _)

/-- On sections over an open, the map induced by `r • f` is `r` times the map induced by `f`. -/
private theorem tilde_map_smul_app {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (r : R)
    (f : M ⟶ N) (W : (Spec R).Opens) (x : Γ(tilde M, W)) :
    (tilde.map (r • f)).app W x = r • (tilde.map f).app W x := by
  refine Subtype.ext (funext fun y ↦ ?_)
  refine (localizationsComapFun_smul r f.hom y (x.1 y)).symm.trans ?_
  exact congrArg (· • StructureSheaf.Localizations.comapFun (σ := RingHom.id R) f.hom y (x.1 y))
    (presheaf_map_ΓSpecIso_inv_apply r W y).symm

/-- The identification `sheafHomTildeΓEquiv` is `R`-linear. -/
theorem sheafHomTildeΓEquiv_smul (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    (H : SheafHom (Spec.structureSheaf R) (tilde M) (tilde N)) (r : R)
    (s : (moduleSpecΓFunctor (R := R)).obj H.obj) :
    sheafHomTildeΓEquiv R M N H (r • s) = r • sheafHomTildeΓEquiv R M N H s := by
  let F := fullyFaithfulTildeOverTop R
  refine F.map_injective ((F.map_preimage _).trans (SheafOfModules.hom_ext ?_))
  refine PresheafOfModules.hom_ext fun ⟨⟨W, Z, i⟩⟩ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine (H.smul_natural ⊤ ((Scheme.ΓSpecIso R).inv.hom r) s (W := W) (leOfHom i) x).trans ?_
  refine Eq.trans ?_ (tilde_map_smul_app r (F.preimage (H.sectionsEquiv ⊤ s)) W x).symm
  let V : (Spec R).Opens := W
  exact congrArg (fun z : Γ(tilde N, V) ↦
      ((Spec R).presheaf.map V.leTop.op ((Scheme.ΓSpecIso R).inv r) : Γ(Spec R, V)) • z)
    (congrFun (congrArg (fun q ↦ q.val.app (op (Over.mk (homOfLE (leOfHom i)))))
      (F.map_preimage (H.sectionsEquiv ⊤ s))) x).symm

/-- The global sections of the internal hom of `M^~` and `N^~` are the `R`-linear maps `M ⟶ N`. -/
def sheafHomTildeΓLinearEquiv
    (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    (H : SheafHom (Spec.structureSheaf R) (tilde M) (tilde N)) :
    ((moduleSpecΓFunctor (R := R)).obj H.obj) ≃ₗ[R] ModuleCat.of R (M ⟶ N) where
  __ := sheafHomTildeΓEquiv R M N H
  map_smul' := sheafHomTildeΓEquiv_smul R M N H

/-- The unit of the `tilde`--global-sections adjunction followed by the global sections of the
adjoint of a map recovers that map. -/
theorem tilde_adjunction_unit_map_counit {R : CommRingCat.{u}}
    {M : ModuleCat R} (Q : (Spec R).Modules)
    (g : M ⟶ moduleSpecΓFunctor.obj Q) :
    (tilde.adjunction (R := R)).unit.app M ≫
      moduleSpecΓFunctor.map
        ((tilde.functor R).map g ≫ (tilde.adjunction (R := R)).counit.app Q) = g := by
  simpa only [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] using
    ((tilde.adjunction (R := R)).homEquiv M Q).apply_symm_apply g

end AlgebraicGeometry
