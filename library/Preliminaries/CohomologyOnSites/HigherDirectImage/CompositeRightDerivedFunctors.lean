/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-
# Cohomology is unchanged by pullback along a morphism to a bigger site

This is Stacks project Lemma Tag `03YU` ("Cohomology on Sites", Lemma 21.7.2),
under the hypotheses of Sites Tag `03A4` (`sites-lemma-bigger-site`).

We work with sites `C` and `D` and a functor `u : C \to D` (called `F` in the
Lean code, following the Mathlib naming convention for the functor inducing
morphisms of sites).  The functor `u` is assumed to satisfy the *bigger-site
hypotheses*:
  (a) `u` is cocontinuous;
  (b) `u` is continuous;
  (c) `u` is fully faithful;
  (d) fibre products (pullbacks) exist in `C` and `u` commutes with them;
  (e) there exist final objects `e_C` of `C` and `e_D` of `D` with
      `u(e_C) = e_D`.

Under these hypotheses `u` induces a triple of adjoint functors on abelian
sheaves
  `g_!    = u.sheafPullback`                (left adjoint, `f^{-1}`),
  `g^{-1} = u.sheafPushforwardContinuous`   (the pullback of abelian sheaves),
  `g_*    = u.sheafPushforwardCocontinuous` (right adjoint),
with adjunctions `g_! \dashv g^{-1}` (`sheafAdjunctionContinuous`) and
`g^{-1} \dashv g_*` (`sheafAdjunctionCocontinuous`).  In particular `g^{-1}` is
*exact* (it has both a left and a right adjoint, Stacks Tag `00XO`/`03A4`), and
`g_! = f^{-1}` is exact as well (Stacks Tag `03A4`).

The main statements assert that `g^{-1}` does not change cohomology, both at the
level of the bounded-below derived category and at the level of the individual
cohomology groups:
  `R\Gamma(C, g^{-1} F) \cong R\Gamma(D, F)`     and  `H^p(C, g^{-1} F) \cong H^p(D, F)`
    (Statement 1, over the whole site)
  `R\Gamma(U, g^{-1} F) \cong R\Gamma(u(U), F)`  and  `H^p(U, g^{-1} F) \cong H^p(u(U), F)`
    (Statement 2, over an object `U`)
naturally in `F` (Statement 3).  The heart of the proof (Statement 4) is that:
  (1) the sections functors agree, `\Gamma(U, g^{-1} F) = \Gamma(u(U), F)`, coming
      from `g^{-1} F (U) = F (u(U))` (and over the whole site from hypothesis (e),
      since `\Gamma(C, -)` is sections at the terminal object);
  (2) `g^{-1}` carries injective abelian sheaves to injective abelian sheaves,
      because it is the right adjoint of the exact functor `g_! = f^{-1}`.

## Conventions / formalization choices

* All sheaves of abelian groups are valued in `Ab` (the category of abelian
  groups, `= AddCommGrp`).  We take the sites `C, D` to be small categories.
* The "bigger-site hypotheses" are bundled below as a `variable` block of
  typeclass / data assumptions.  Hypotheses (a)-(e) are recorded directly.  The
  Stacks-project *consequences* of (a)-(e) that Mathlib does not yet derive
  automatically -- namely that `g^{-1}` admits the (exact) left adjoint
  `g_! = f^{-1}` and the right adjoint `g_*`, i.e. that `g^{-1}` is exact, and
  that `g_! = f^{-1}` is exact -- are recorded as the typeclass hypotheses
    `[(F.sheafPushforwardContinuous Ab J K).IsRightAdjoint]`     (existence of `g_!`),
    `[\forall P, F.op.HasPointwiseRightKanExtension P]`          (existence of `g_*`),
    `[(F.sheafPullback Ab J K).PreservesMonomorphisms]`          (exactness of `g_!`).
  These are precisely the Lean-side packaging of the Stacks-project facts
  (Tags `00XO`, `00XS`, `03A4`); from them the *exactness of* `g^{-1}` (both
  `PreservesFiniteLimits` and `PreservesFiniteColimits`), its additivity, and the
  *preservation of injectives* by `g^{-1}` are all **derived** below (they are
  not assumed).
* `\Gamma(U, -) : Sheaf J Ab \to Ab` is the sections functor over an object `U`,
  `(sheafSections J Ab).obj (op U)`.
* `\Gamma(C, -) : Sheaf J Ab \to Ab` is the global sections over the site, the
  limit over `Cᵒᵖ` of the underlying presheaf, i.e. `Mor_{PSh}(e, -)` with `e`
  the terminal presheaf (`siteSections`).  When `C` has a terminal object `e_C`
  this agrees with `\Gamma(e_C, -)` (`siteSections_iso_sections`).
* `H^p(U, -) = R^p \Gamma(U, -)` is the `p`-th right derived functor of
  `\Gamma(U, -)` (`cohomology`); likewise `H^p(C, -) = R^p \Gamma(C, -)`
  (`siteCohomology`).
* `R\Gamma(U, -)` (resp. `R\Gamma(C, -)`) is modelled as the right-derived functor
  to the homotopy category of bounded-below cochain complexes
  `K^+(Ab) = HomotopyCategory Ab (ComplexShape.up ℕ)`, the standard
  injective-resolution model of the bounded-below derived category `D^+(\mathbf Z)`
  for objects of `Ab`; this is `RGamma` (resp. `RGammaSite`).  Applying the
  homology functor `H^p` recovers `H^p` from `R\Gamma`.

## Note on the formalization of the Main Statement(s)

Each cohomology-comparison statement is accompanied by a *canonical*
natural-isomorphism `def` (e.g. `derivedObjectIso`, `cohomologyObjectIso`,
`derivedSiteIso`, `cohomologySiteIso`) realising the isomorphism explicitly as an
isomorphism of functors `Sheaf K Ab ⥤ D^+(\mathbf Z)` (resp. `Sheaf K Ab ⥤ Ab`);
the `theorem` versions then record the corresponding existence statements (which
are exactly Statements 1-3, naturally in the sheaf).
-/

open CategoryTheory Limits Opposite

universe v u

namespace DCAG.Cohomology.CompositeRightDerived

/-! ## Generic homological algebra input

The mathematical heart of Statement 4 ⇒ Statements 1-2 is the following general
fact: if `L : C ⥤ D` is an *exact* functor between abelian categories with
enough injectives that moreover *preserves injective objects*, then for any
additive `G : D ⥤ E` the right derived functor of the composite `L ⋙ G` is the
composite of `L` with the right derived functor of `G`:
  `(L ⋙ G).rightDerived n ≅ L ⋙ G.rightDerived n`,
both at the level of cohomology groups (`compRightDerivedNatIso`) and at the
level of the bounded-below derived category modelled in `K^+`
(`compRightDerivedToHomotopyCategoryNatIso`).  This is because `L` carries an
injective resolution of `X` to an injective resolution of `L X`, so both sides
are computed by the same complex. -/

/-- An exact functor `L` preserving injectives sends an injective resolution of
`X` to an injective resolution of `L X`. -/
noncomputable def mapInjRes {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [L.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X) :
    InjectiveResolution (L.obj X) where
  cocomplex := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  injective := fun n => by
    have : Injective (I.cocomplex.X n) := I.injective n
    exact L.injective_obj (I.cocomplex.X n)
  hasHomology := by
    have := L.preservesHomologyOfExact; intro i; infer_instance
  ι := (HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℕ) 0).inv.app X ≫
    (L.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
  quasiIso := by
    have := L.preservesHomologyOfExact
    have : QuasiIso ((L.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) := inferInstance
    infer_instance

/-- The right derived functor of a natural isomorphism is a natural
isomorphism (cohomology-group level). -/
noncomputable def rightDerivedNatIso {C D : Type*} [Category C] [Category D] [Abelian C]
    [HasInjectiveResolutions C] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ≅ G) (n : ℕ) : F.rightDerived n ≅ G.rightDerived n where
  hom := NatTrans.rightDerived α.hom n
  inv := NatTrans.rightDerived α.inv n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, α.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, α.inv_hom_id, NatTrans.rightDerived_id]

/-- **Composite right-derived functor (cohomology-group level).** For `L : C ⥤ D`
exact and preserving injective objects, and `G : D ⥤ E` additive,
`(L ⋙ G).rightDerived n ≅ L ⋙ G.rightDerived n`, naturally.  This is the
homological-algebra engine behind Statements 1-2 of the problem (Stacks Tag
`015Z` applied to `L = g^{-1}`). -/
noncomputable def compRightDerivedNatIso {C D E : Type*} [Category C] [Category D] [Category E]
    [Abelian C] [HasInjectiveResolutions C] [Abelian D] [HasInjectiveResolutions D] [Abelian E]
    (L : C ⥤ D) (G : D ⥤ E) [L.Additive] [G.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L.PreservesInjectiveObjects]
    (n : ℕ) :
    (L ⋙ G).rightDerived n ≅ L ⋙ G.rightDerived n :=
  NatIso.ofComponents
    (fun X =>
      let I := injectiveResolution X
      (I.isoRightDerivedObj (L ⋙ G) n) ≪≫ (eqToIso rfl) ≪≫
        ((mapInjRes L I).isoRightDerivedObj G n).symm)
    (by
      intro X Y f
      set IX := injectiveResolution X
      set IY := injectiveResolution Y
      set φ : IX.cocomplex ⟶ IY.cocomplex := InjectiveResolution.desc f IY IX
      have hcompC : IX.ι.f 0 ≫ φ.f 0 = f ≫ IY.ι.f 0 := by
        have h0 := HomologicalComplex.congr_hom (InjectiveResolution.desc_commutes f IY IX) 0
        rwa [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          CochainComplex.single₀_map_f_zero] at h0
      set ψ : (mapInjRes L IX).cocomplex ⟶ (mapInjRes L IY).cocomplex :=
        (L.mapHomologicalComplex (ComplexShape.up ℕ)).map φ with hψ
      have hcompD : (mapInjRes L IX).ι.f 0 ≫ ψ.f 0 = L.map f ≫ (mapInjRes L IY).ι.f 0 := by
        have e1 : (mapInjRes L IX).ι.f 0 = L.map (IX.ι.f 0) := by dsimp [mapInjRes]; simp
        have e2 : (mapInjRes L IY).ι.f 0 = L.map (IY.ι.f 0) := by dsimp [mapInjRes]; simp
        have e3 : ψ.f 0 = L.map (φ.f 0) := by simp [hψ]
        rw [e1, e2, e3, ← L.map_comp, ← L.map_comp, hcompC]
      have hL := InjectiveResolution.isoRightDerivedObj_hom_naturality f IX IY φ hcompC (L ⋙ G) n
      have hR := InjectiveResolution.isoRightDerivedObj_inv_naturality (L.map f)
        (mapInjRes L IX) (mapInjRes L IY) ψ hcompD G n
      simp only [eqToIso_refl, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.id_comp,
        Functor.comp_map, Category.assoc]
      rw [← Category.assoc, hL, Category.assoc, hR]
      rfl)

/-! ## Setup: sites, abelian sheaves, sections functors -/

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (F : C ⥤ D)

/-! ### Main Definition(s) -/

/-- `lim : (Cᵒᵖ ⥤ Ab) ⥤ Ab` is additive (it preserves binary products). -/
noncomputable instance limAb_additive :
    (lim : (Cᵒᵖ ⥤ Ab.{u}) ⥤ Ab.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-! ## The bigger-site hypotheses

We bundle hypotheses (a)-(e) as typeclass / data assumptions, together with the
Mathlib-side packaging of their Stacks-project consequences on abelian sheaves
(see the conventions in the header). -/

end DCAG.Cohomology.CompositeRightDerived
