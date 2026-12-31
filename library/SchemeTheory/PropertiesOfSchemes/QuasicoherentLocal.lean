/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Quasi-coherence is local on the base

A module on a scheme `X` is quasi-coherent if its restrictions to the members of an open covering
are.

## Main definitions

* `DCAG.Modules.presentationOver`: a presentation of `M|_U` as a presentation of `M.over U`, the
  same module on the slice site `Over U`.

## Main results

* `DCAG.Modules.isQuasicoherent_of_presentation`: a module with a global presentation on each member
  of an open covering is quasi-coherent.
* `DCAG.Modules.isQuasicoherent_of_restrict`: quasi-coherence is local on the base.

## References

* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
* [Stacks Project, Tag 01BE](https://stacks.math.columbia.edu/tag/01BE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (restrictFunctor restrictFunctorComp restrictFunctorCongr
  restrictFunctorId presentationRestrict)

universe w u v₁ u₁

namespace DCAG.Modules

/-- A presentation of a sheaf of modules, transported along an isomorphism. -/
noncomputable def presentationOfIso {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat]
    [J.WEqualsLocallyBijective AddCommGrpCat] {M N : SheafOfModules.{u} R} (e : M ≅ N)
    (P : M.Presentation) : N.Presentation :=
  Presentation.ofIsIso e.hom P

variable {X : Scheme.{u}}

/-- Sheaves of modules on the slice site `Over U` are the sheaves of modules on the open subscheme
`U`. This is `AlgebraicGeometry.Scheme.Modules.overEquiv`, with both sides written as
`SheafOfModules`. -/
noncomputable def overEquivAux (U : X.Opens) :
    SheafOfModules.{u} (X.ringCatSheaf.over U) ≌
      SheafOfModules.{u} ((Opens.sheafRestrict U).obj X.ringCatSheaf) :=
  Opens.sheafOfModulesEquivOver U X.ringCatSheaf

/-- A presentation on the open subscheme `U` of the sheaf that corresponds to `M` gives a
presentation of `M` on the slice site `Over U`. -/
noncomputable def presentationOverOfFunctorIso (U : X.Opens)
    {M : SheafOfModules.{u} (X.ringCatSheaf.over U)}
    {N : SheafOfModules.{u} ((Opens.sheafRestrict U).obj X.ringCatSheaf)}
    (e : (overEquivAux U).functor.obj M ≅ N) (P : N.Presentation) : M.Presentation :=
  presentationOfIso
    (((overEquivAux U).unitIso.app M ≪≫ (overEquivAux U).inverse.mapIso e).symm)
    (P.map (overEquivAux U).inverse
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm)

/-- A presentation of `M|_U` gives a presentation of `M.over U`, the same module on the slice site
`Over U`. -/
noncomputable def presentationOver {U : X.Opens} {M : X.Modules}
    (P : (M.restrict U.ι).Presentation) : (M.over U).Presentation :=
  presentationOverOfFunctorIso U ((Scheme.Modules.overFunctorEquiv U).app M) P

/-- The quasi-coherent data of an open covering of `X` with a presentation of the restriction of `M`
to each member. -/
noncomputable def quasicoherentDataOfPresentation (M : X.Modules) {I : Type w}
    (U : I → X.Opens) (hU : iSup U = ⊤) (P : ∀ i, (M.restrict (U i).ι).Presentation) :
    QuasicoherentData.{w, u, u, u} M where
  I := I
  X := U
  coversTop := (Opens.coversTop_iff (T := (X : TopCat.{u})) U).mpr hU
  presentation i := presentationOver (P i)

/-- A module on a scheme which has a presentation on every member of an open covering is
quasi-coherent. -/
theorem isQuasicoherent_of_presentation (M : X.Modules) {I : Type w} (U : I → X.Opens)
    (hU : iSup U = ⊤) (P : ∀ i, (M.restrict (U i).ι).Presentation) : M.IsQuasicoherent :=
  (quasicoherentDataOfPresentation M U hU P).isQuasicoherent

/-- A presentation of `(M|_U)|_W`, for an open `W` of `U`, gives a presentation of `M|_{U.ι ''ᵁ W}`.
-/
noncomputable def presentationRestrictImage {M : X.Modules} (U : X.Opens)
    (W : U.toScheme.Opens) (P : ((M.restrict U.ι).restrict W.ι).Presentation) :
    (M.restrict (U.ι ''ᵁ W).ι).Presentation :=
  letI e := U.ι.isoImage W
  letI iso₁ : restrictFunctor U.ι ⋙ restrictFunctor W.ι ≅
      restrictFunctor (U.ι ''ᵁ W).ι ⋙ restrictFunctor e.hom :=
    (restrictFunctorComp W.ι U.ι).symm ≪≫
      (restrictFunctorCongr (Scheme.Hom.isoImage_hom_ι U.ι W)).symm ≪≫
      restrictFunctorComp e.hom (U.ι ''ᵁ W).ι
  letI iso₂ : restrictFunctor e.hom ⋙ restrictFunctor e.inv ≅ 𝟭 _ :=
    (restrictFunctorComp e.inv e.hom).symm ≪≫
      restrictFunctorCongr e.inv_hom_id ≪≫ restrictFunctorId
  presentationOfIso (iso₂.app (M.restrict (U.ι ''ᵁ W).ι))
    (presentationRestrict e.inv (presentationOfIso (iso₁.app M) P))

/-- A module on a scheme whose restriction to every member of an open covering is quasi-coherent, is
quasi-coherent. -/
theorem isQuasicoherent_of_restrict (M : X.Modules) {I : Type w} (U : I → X.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, (M.restrict (U i).ι).IsQuasicoherent) : M.IsQuasicoherent := by
  choose κ W P hcov _ using fun i ↦
    have := h i
    Scheme.Modules.exists_isOpenCover_presentation (M.restrict (U i).ι)
  refine isQuasicoherent_of_presentation M (I := Σ i, κ i)
    (fun j ↦ (U j.1).ι ''ᵁ W j.1 j.2) ?_ fun j ↦ presentationRestrictImage _ _ (P j.1 j.2)
  have key (i : I) : ⨆ k, (U i).ι ''ᵁ W i k = U i :=
    (Scheme.Hom.image_iSup (U i).ι (W i)).symm.trans <| by
      rw [show ⨆ k, W i k = ⊤ from hcov i]; exact (U i).ι_image_top
  rw [iSup_sigma, ← hU]
  exact iSup_congr key

end DCAG.Modules
