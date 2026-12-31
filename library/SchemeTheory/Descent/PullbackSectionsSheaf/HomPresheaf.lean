/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/PullbackSectionsSheaf/HomPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.QuasiCoherent.DescentData

/-!
# The sections of the pullbacks of a module as morphisms from the structure sheaf

Let `F` be a quasi-coherent module on a scheme `S`. The global sections of `T^* F` are the morphisms
`T^* 𝒪_S ⟶ T^* F`, so the presheaf `T ↦ Γ(T, T^* F)` on the schemes over `S` is, as a presheaf of
types, `CategoryTheory.Pseudofunctor.presheafHom` of the pullback pseudofunctor of modules.

## Main definitions

* `AlgebraicGeometry.pullbackSectionsHomEquiv`: the global sections of `T^* F` are the morphisms
  `T^* 𝒪_S ⟶ T^* F`.
* `AlgebraicGeometry.quasiCoherentPresheafIsoPresheafHom`: the isomorphism of presheaves of types.

## Main results

* `AlgebraicGeometry.modulePullbackPseudofunctor_pullHom`: the pullback of morphisms in the pullback
  pseudofunctor in terms of `Scheme.Modules.pullbackComp` and `Scheme.Modules.pullbackCongr`.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- For a scheme `T` over `S` and a module `F` on `S`, the global sections of `T^* F` are the
morphisms `T^* 𝒪_S ⟶ T^* F`. -/
noncomputable def pullbackSectionsHomEquiv (F : S.Modules) {T : Over S} :
    Γ((Scheme.Modules.pullback T.hom).obj F, ⊤) ≃
      (modulePullbackPseudofunctor.presheafHom (Scheme.unitModule S) F).obj (op T) :=
  (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback T.hom).obj F)).trans
    ((Scheme.Modules.pullbackUnitIso T.hom).homCongr (Iso.refl _)).symm

/-- The morphism `T^* 𝒪_S ⟶ T^* F` of a section is that from `𝒪_T`, preceded by the isomorphism
`T^* 𝒪_S ≅ 𝒪_T`. -/
lemma pullbackSectionsHomEquiv_apply (F : S.Modules) (T : Over S)
    (x : Γ((Scheme.Modules.pullback T.hom).obj F, ⊤)) :
    pullbackSectionsHomEquiv F x = (Scheme.Modules.pullbackUnitIso T.hom).hom ≫
      Scheme.Modules.unitHomEquivTop _ x := by
  change (Scheme.Modules.pullbackUnitIso T.hom).hom ≫
      Scheme.Modules.unitHomEquivTop _ x ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- For `f ≫ g = h`, the pullback of a morphism `g^* M ⟶ g^* N` along `f` is `f^* φ`, up to the
isomorphisms `f^* g^* ≅ h^*`. -/
lemma modulePullbackPseudofunctor_pullHom {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) (M N : Z.Modules)
    (φ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := modulePullbackPseudofunctor) φ f h h w w =
      (Scheme.Modules.pullbackCongr w).inv.app M ≫
        (Scheme.Modules.pullbackComp f g).inv.app M ≫
        (Scheme.Modules.pullback f).map φ ≫
        (Scheme.Modules.pullbackComp f g).hom.app N ≫
        (Scheme.Modules.pullbackCongr w).hom.app N := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp, Category.comp_id]
  rfl

/-- The bijection `pullbackSectionsHomEquiv` is natural in the scheme over `S`. -/
lemma pullbackSectionsHomEquiv_naturality (F : S.Modules) {T U : Over S} (g : U ⟶ T)
    (sT : Γ((Scheme.Modules.pullback T.hom).obj F, ⊤)) :
    pullbackSectionsHomEquiv F (T := U) (pullbackSectionsMap F g sT) =
      (modulePullbackPseudofunctor.presheafHom (Scheme.unitModule S) F).map (op g)
        (pullbackSectionsHomEquiv F (T := T) sT) := by
  rw [pullbackSectionsHomEquiv_apply, pullbackSectionsHomEquiv_apply]
  change _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    (F := modulePullbackPseudofunctor) _ g.left U.hom U.hom (Over.w g) (Over.w g)
  rw [modulePullbackPseudofunctor_pullHom,
    ← Scheme.Modules.pullbackUnitIso_comp_eq g.left T.hom U.hom (Over.w g), Functor.map_comp]
  simp only [Category.assoc]
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  convert! Scheme.Modules.pullbackUnitIso_sections_naturality g.left
      ((Scheme.Modules.pullback T.hom).obj F) ((Scheme.Modules.pullback U.hom).obj F)
      ((Scheme.Modules.pullbackComp g.left T.hom).hom.app F ≫
        (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F) sT using 1

/-- The presheaf `T ↦ Γ(T, T^* F)` of types is isomorphic to the presheaf of the morphisms
`T^* 𝒪_S ⟶ T^* F`. -/
noncomputable def quasiCoherentPresheafIsoPresheafHom (F : S.Modules) :
    (quasiCoherentPresheafFunctor S F ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      modulePullbackPseudofunctor.presheafHom (Scheme.unitModule S) F := by
  let P := quasiCoherentPresheaf S F
  refine NatIso.ofComponents (fun T ↦ Equiv.toIso
    ((Functor.mapIso (CategoryTheory.forget AddCommGrpCat) (P.objIso T)).toEquiv.trans
      (pullbackSectionsHomEquiv F (T := T.unop)))) ?_
  rintro ⟨T⟩ ⟨U⟩ ⟨g⟩
  ext s
  let sT := (P.objIso (op T)).hom.hom s
  have hmap : (P.objIso (op U)).hom.hom ((P.functor.map (op g)).hom s) =
      pullbackSectionsMap F g sT := by
    simpa [sT] using congrArg (fun k ↦ k sT) (P.map_objIso (op g))
  change pullbackSectionsHomEquiv F (T := U)
      ((P.objIso (op U)).hom.hom ((P.functor.map (op g)).hom s)) =
    (modulePullbackPseudofunctor.presheafHom (Scheme.unitModule S) F).map (op g)
      (pullbackSectionsHomEquiv F (T := T) sT)
  rw [hmap, pullbackSectionsHomEquiv_naturality]

end AlgebraicGeometry
