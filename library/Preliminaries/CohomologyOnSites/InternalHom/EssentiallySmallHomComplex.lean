/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EssentiallySmallHomComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.QuasiIsoInvariance
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison

/-!
# The internal Hom complex on an essentially small ringed site

Let `X` be a ringed site whose morphisms, structure sheaf and modules lie in the universe `u` and
whose category is essentially `u`-small. For complexes `L` and `M` of `O`-modules the terms of
`sheafHomComplex X L M` have sections in a larger universe, but these are `u`-small. This file
constructs the internal Hom complex as a complex of `O`-modules with sections in `u`.

## Main definitions

* `CategoryTheory.Functor.FullyFaithful.liftCochainComplex`: a complex whose terms are images under
  a fully faithful additive functor, as a complex in the source of the functor.
* `AlgebraicGeometry.RingedSite.sheafHomComplexSmall`: the internal Hom complex `SheafHom(L, M)`
  with sections in `u`.
* `AlgebraicGeometry.RingedSite.homMapSmall`: the morphism that `L' ⟶ L` and `M ⟶ M'` induce.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomComplexSmallIso`: up to the universe of the sections
  `sheafHomComplexSmall X L M` is `sheafHomComplex X L M`.
* `AlgebraicGeometry.RingedSite.homMapSmall_quasiIso`: quasi-isomorphisms of sources and of
  K-injective targets induce a quasi-isomorphism.

## References

* [Stacks Project, Tag 0A95](https://stacks.math.columbia.edu/tag/0A95)
* [Stacks Project, Tag 0A8X](https://stacks.math.columbia.edu/tag/0A8X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe c u

namespace CategoryTheory.Functor.FullyFaithful

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful)

/-- Let `F : C ⥤ D` be fully faithful and additive, and let `K` be a cochain complex in `D` with
isomorphisms `F(Y n) ≅ K.X n`. The cochain complex in `C` with the terms `Y n` whose image is `K`.
-/
def liftCochainComplex (K : CochainComplex D ℤ) (Y : ℤ → C) (e : ∀ n, F.obj (Y n) ≅ K.X n) :
    CochainComplex C ℤ where
  X := Y
  d i j := hF.preimage ((e i).hom ≫ K.d i j ≫ (e j).inv)
  shape i j h := by
    rw [K.shape i j h]
    exact hF.map_injective (by simp)
  d_comp_d' i j k _ _ := hF.map_injective (by simp)

/-- The image of `liftCochainComplex` under `F` is the given complex. -/
def liftCochainComplexIso (K : CochainComplex D ℤ) (Y : ℤ → C)
    (e : ∀ n, F.obj (Y n) ≅ K.X n) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (hF.liftCochainComplex K Y e) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents e (fun i j _ ↦ by simp [liftCochainComplex])

/-- In degree `n` the isomorphism `liftCochainComplexIso` is `e n`. -/
@[simp]
theorem liftCochainComplexIso_hom_f (K : CochainComplex D ℤ) (Y : ℤ → C)
    (e : ∀ n, F.obj (Y n) ≅ K.X n) (n : ℤ) :
    (hF.liftCochainComplexIso K Y e).hom.f n = (e n).hom := rfl

/-- In degree `n` the inverse of `liftCochainComplexIso` is the inverse of `e n`. -/
@[simp]
theorem liftCochainComplexIso_inv_f (K : CochainComplex D ℤ) (Y : ℤ → C)
    (e : ∀ n, F.obj (Y n) ≅ K.X n) (n : ℤ) :
    (hF.liftCochainComplexIso K Y e).inv.f n = (e n).inv := rfl

variable {K K' K'' : CochainComplex D ℤ} {Y Y' Y'' : ℤ → C} (e : ∀ n, F.obj (Y n) ≅ K.X n)
  (e' : ∀ n, F.obj (Y' n) ≅ K'.X n) (e'' : ∀ n, F.obj (Y'' n) ≅ K''.X n)

/-- The morphism of complexes in `C` whose image under `F` is `φ`. -/
def liftCochainComplexMap (φ : K ⟶ K') :
    hF.liftCochainComplex K Y e ⟶ hF.liftCochainComplex K' Y' e' where
  f n := hF.preimage ((e n).hom ≫ φ.f n ≫ (e' n).inv)
  comm' i j _ := hF.map_injective (by simp [liftCochainComplex])

/-- Under `liftCochainComplexIso` the image of `liftCochainComplexMap φ` is `φ`. -/
theorem map_liftCochainComplexMap (φ : K ⟶ K') :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (hF.liftCochainComplexMap e e' φ) =
      (hF.liftCochainComplexIso K Y e).hom ≫ φ ≫ (hF.liftCochainComplexIso K' Y' e').inv := by
  ext n
  simp [liftCochainComplexMap]

/-- The construction `liftCochainComplexMap` preserves identities. -/
theorem liftCochainComplexMap_id :
    hF.liftCochainComplexMap e e (𝟙 K) = 𝟙 _ := by
  ext n
  exact hF.map_injective (by simp [liftCochainComplexMap, liftCochainComplex])

/-- The construction `liftCochainComplexMap` preserves compositions. -/
theorem liftCochainComplexMap_comp (φ : K ⟶ K') (ψ : K' ⟶ K'') :
    hF.liftCochainComplexMap e e'' (φ ≫ ψ) =
      hF.liftCochainComplexMap e e' φ ≫ hF.liftCochainComplexMap e' e'' ψ := by
  ext n
  exact hF.map_injective (by simp [liftCochainComplexMap, liftCochainComplex])

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful)
  {K K' : CochainComplex D ℤ} {Y Y' : ℤ → C} (e : ∀ n, F.obj (Y n) ≅ K.X n)
  (e' : ∀ n, F.obj (Y' n) ≅ K'.X n)

/-- If `F` is a fully faithful additive functor of abelian categories that preserves homology, then
`liftCochainComplexMap φ` is a quasi-isomorphism if and only if `φ` is one. -/
theorem quasiIso_liftCochainComplexMap_iff [F.PreservesHomology]
    (φ : K ⟶ K') : QuasiIso (hF.liftCochainComplexMap e e' φ) ↔ QuasiIso φ := by
  have : F.Full := hF.full
  have : F.Faithful := hF.faithful
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F, map_liftCochainComplexMap]
  exact quasiIso_iff_of_arrow_mk_iso _ φ
    (Arrow.isoMk (hF.liftCochainComplexIso K Y e) (hF.liftCochainComplexIso K' Y' e') (by simp))

end CategoryTheory.Functor.FullyFaithful

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{c, u, u}) [EssentiallySmall.{u} X.C]

/-- The sheaves of modules with sections in `u` on a slice of an essentially `u`-small site form a
locally `u`-small category. -/
instance locallySmall_sheafOfModules_over (U : X.C) :
    LocallySmall.{u} (SheafOfModules.{u}
      ((ringSheaf X.O).over U)) := by
  have := DCAG.locallySmall_presheafOfModules_of_essentiallySmall.{u}
    ((ringSheaf X.O).over U).obj
  exact locallySmall_of_faithful.{u} (SheafOfModules.forget _)

variable (L M : CochainComplex
  (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The sections of the terms of the internal Hom complex are `u`-small if the site is essentially
`u`-small. -/
instance small_sheafHomComplex_X (n : ℤ) (U : X.Cᵒᵖ) :
    Small.{u} (((sheafHomComplex X L M).obj.X n).val.obj U) := by
  have : Small.{u} (Triplet n) := small_of_injective
    (f := fun T : Triplet n ↦ (ULift.up.{u} T.p, ULift.up.{u} T.q)) (by
      rintro ⟨p, q, h⟩ ⟨p', q', h'⟩ hh
      simp only [Prod.mk.injEq, ULift.up.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)
  have : Small.{u} (Cochain (restrictComplex X L U.unop) (restrictComplex X M U.unop) n) :=
    inferInstanceAs (Small.{u} (∀ T : Triplet n, _ ⟶ _))
  exact small_of_injective ((sheafHomComplex X L M).sectionsEquiv U.unop n).injective

/-- The internal Hom complex `SheafHom(L, M)` on an essentially `u`-small ringed site, as a complex
of `O`-modules with sections in `u`. -/
def sheafHomComplexSmall :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ :=
  (DCAG.SheafOfModules.moduleULiftFullyFaithful.{max c u}
      (ringSheaf X.O)).liftCochainComplex
    (sheafHomComplex X L M).obj
    (fun n ↦ DCAG.SheafOfModules.sheafShrink.{u, max c u}
      (ringSheaf X.O) ((sheafHomComplex X L M).obj.X n))
    (fun n ↦ DCAG.SheafOfModules.sheafShrinkIso.{u, max c u}
      (ringSheaf X.O) ((sheafHomComplex X L M).obj.X n))

/-- Up to the universe of the sections `sheafHomComplexSmall X L M` is `sheafHomComplex X L M`. -/
def sheafHomComplexSmallIso :
    ((DCAG.SheafOfModules.moduleULift.{max c u}
        (ringSheaf X.O)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (sheafHomComplexSmall X L M) ≅
      (sheafHomComplex X L M).obj :=
  (DCAG.SheafOfModules.moduleULiftFullyFaithful.{max c u}
    (ringSheaf X.O)).liftCochainComplexIso _ _ _

variable {L M} {L' M' L'' M'' : CochainComplex
  (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The morphism `SheafHom(L, M) ⟶ SheafHom(L', M')` that `k : L' ⟶ L` and `m : M ⟶ M'` induce. -/
def homMapSmall (k : L' ⟶ L) (m : M ⟶ M') :
    sheafHomComplexSmall X L M ⟶ sheafHomComplexSmall X L' M' :=
  (DCAG.SheafOfModules.moduleULiftFullyFaithful.{max c u}
    (ringSheaf X.O)).liftCochainComplexMap _ _ (homMap X k m)

/-- The identities of `L` and `M` induce the identity of `SheafHom(L, M)`. -/
theorem homMapSmall_id (L M : CochainComplex
    (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    homMapSmall X (𝟙 L) (𝟙 M) = 𝟙 _ := by
  rw [homMapSmall, homMap_id]
  exact Functor.FullyFaithful.liftCochainComplexMap_id _ _

/-- The morphism that compositions `k' ≫ k` and `m ≫ m'` induce is the composition of the morphisms
that `k`, `m` and `k'`, `m'` induce. -/
theorem homMapSmall_comp (k : L' ⟶ L) (k' : L'' ⟶ L') (m : M ⟶ M') (m' : M' ⟶ M'') :
    homMapSmall X (k' ≫ k) (m ≫ m') = homMapSmall X k m ≫ homMapSmall X k' m' := by
  rw [homMapSmall, ← homMap_comp]
  exact Functor.FullyFaithful.liftCochainComplexMap_comp _ _ _ _ _ _

variable [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J AddCommGrpCat.{max c u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}]

omit [EssentiallySmall.{u} X.C] in
/-- The functor that changes the universe of the sections of a sheaf of `O`-modules from `u` to
`max c u` preserves homology. -/
theorem preservesHomology_moduleULift :
    (DCAG.SheafOfModules.moduleULift.{max c u, u}
      (ringSheaf X.O)).PreservesHomology := by
  have := DCAG.SheafOfModules.preservesFiniteLimits_moduleULift
    (R := ringSheaf X.O)
  have := DCAG.SheafOfModules.preservesFiniteColimits_moduleULift.{max c u, u}
    (ringSheaf X.O)
  infer_instance

variable [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Quasi-isomorphisms `l : L' ⟶ L` and `i : I' ⟶ I`, where `I'` and `I` are K-injective, induce a
quasi-isomorphism `SheafHom(L, I') ⟶ SheafHom(L', I)`. -/
theorem homMapSmall_quasiIso {I' I : CochainComplex
      (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (i : I' ⟶ I) [QuasiIso i] [I'.IsKInjective] [I.IsKInjective]
    (l : L' ⟶ L) [QuasiIso l] : QuasiIso (homMapSmall X l i) := by
  have := preservesHomology_moduleULift X
  exact (Functor.FullyFaithful.quasiIso_liftCochainComplexMap_iff _ _ _ _).2
    (homMap_quasiIso X i l)

end AlgebraicGeometry.RingedSite

end
