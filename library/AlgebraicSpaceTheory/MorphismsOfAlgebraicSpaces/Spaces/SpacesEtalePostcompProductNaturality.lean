/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtalePostcompProductNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpacesEtalePostcompProductFunctor

/-!
# Change of the étale morphism in a base change

Let `U` and `R` be algebraic spaces étale over `X` and let `θ : R ⟶ U` be a morphism over `X`. The
morphism `V ×_X R ⟶ V ×_X U` is natural in `V`. For a morphism `X ⟶ Y`, the morphism
`V ×_Y R ⟶ V ×_Y U` is the morphism of products `R ⨯ (V ×_Y X) ⟶ U ⨯ (V ×_Y X)` given by `θ`. For
`R = U ×_X U` and its two projections these are the two parallel arrows whose equalizer describes
the direct image of a module by a chart `U`
(`AlgebraicGeometry.Space.exact_moduleChartDirectImage`).

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w w' u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X U R Y : AlgebraicSpaces B S hS} (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom)
    {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom) (θ : R ⟶ U) (hθ : θ ≫ τ = ρ)

/-! ### Base change to `X` -/

section

variable (bcρ : SpacesBaseChange B S hS ρ) (bcτ : SpacesBaseChange B S hS τ)

/-- The morphism `V ×_X R ⟶ V ×_X U` is natural in `V`. -/
theorem postcompBaseChangeOverMap_naturality {V V' : SpacesEtale B S hS X} (k : V ⟶ V') :
    (spacesEtalePostcomp B S hS ρ hρ).map (bcρ.functor.map k) ≫
        postcompBaseChangeOverMap B S hS τ hτ hρ θ hθ bcρ bcτ V' =
      postcompBaseChangeOverMap B S hS τ hτ hρ θ hθ bcρ bcτ V ≫
        (spacesEtalePostcomp B S hS τ hτ).map (bcτ.functor.map k) := by
  refine isPullbackOverEtale_hom_ext B S hS τ hτ
    (postcompBaseChangeFst B S hS τ hτ bcτ V') (postcompBaseChangeSnd B S hS τ hτ bcτ V')
    (isPullback_postcompBaseChange B S hS τ hτ bcτ V') ?_ ?_
  · rw [Category.assoc, postcompBaseChangeOverMap_fst, ← Category.assoc,
      postcompBaseChange_map_fst, Category.assoc, postcompBaseChange_map_fst,
      postcompBaseChangeOverMap_fst]
  · rw [Category.assoc, postcompBaseChangeOverMap_snd, postcompBaseChange_map_snd,
      Category.assoc, postcompBaseChange_map_snd, ← Category.assoc,
      postcompBaseChangeOverMap_snd]

/-- The morphism `V ×_X R ⟶ V ×_X U`, natural in `V`. -/
noncomputable def postcompBaseChangeOverMapNat :
    bcρ.functor ⋙ spacesEtalePostcomp B S hS ρ hρ ⟶
      bcτ.functor ⋙ spacesEtalePostcomp B S hS τ hτ where
  app V := postcompBaseChangeOverMap B S hS τ hτ hρ θ hθ bcρ bcτ V
  naturality _ _ k := postcompBaseChangeOverMap_naturality B S hS τ hτ hρ θ hθ bcρ bcτ k

end

/-! ### Base change to `Y` -/

variable (f : X ⟶ Y)

/-- The morphism `V ×_Y R ⟶ V ×_Y U` of algebraic spaces étale over `X`, natural in `V` étale over
`Y`. -/
noncomputable def postcompBaseChangeCompOverMapNat :
    (spacesBaseChange B S hS (ρ ≫ f)).functor ⋙ spacesEtalePostcomp B S hS ρ hρ ⟶
      (spacesBaseChange B S hS (τ ≫ f)).functor ⋙ spacesEtalePostcomp B S hS τ hτ :=
  Functor.whiskerRight (spacesBaseChangeComp B S hS ρ f).inv
      (spacesEtalePostcomp B S hS ρ hρ) ≫
    Functor.whiskerLeft (spacesBaseChange B S hS f).functor
      (postcompBaseChangeOverMapNat B S hS τ hτ hρ θ hθ (spacesBaseChange B S hS ρ)
        (spacesBaseChange B S hS τ)) ≫
    Functor.whiskerRight (spacesBaseChangeComp B S hS τ f).hom
      (spacesEtalePostcomp B S hS τ hτ)

/-- Under `V ×_Y R ≅ R ⨯ (V ×_Y X)` and `V ×_Y U ≅ U ⨯ (V ×_Y X)` the morphism `V ×_Y R ⟶ V ×_Y U`
is the one given by `θ`. -/
theorem postcompBaseChangeCompOverMapNat_prodIso :
    postcompBaseChangeCompOverMapNat B S hS τ hτ hρ θ hθ f ≫
        (postcompBaseChangeCompProdIso B S hS τ hτ f).hom =
      (postcompBaseChangeCompProdIso B S hS ρ hρ f).hom ≫
        Functor.whiskerLeft (spacesBaseChange B S hS f).functor
          (prod.functor.map (etaleOverMap B S hS τ hτ hρ θ hθ)) := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  have hcancel : (spacesEtalePostcomp B S hS τ hτ).map
        ((spacesBaseChangeComp B S hS τ f).hom.app V) ≫
      (spacesEtalePostcomp B S hS τ hτ).map
        ((spacesBaseChangeComp B S hS τ f).inv.app V) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact (spacesEtalePostcomp B S hS τ hτ).map_id _
  simp only [postcompBaseChangeCompOverMapNat, postcompBaseChangeCompProdIso,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.assoc, Category.id_comp]
  rw [← Category.assoc ((spacesEtalePostcomp B S hS τ hτ).map
      ((spacesBaseChangeComp B S hS τ f).hom.app V)), hcancel, Category.id_comp]
  exact congrArg (fun m ↦ (spacesEtalePostcomp B S hS ρ hρ).map
      ((spacesBaseChangeComp B S hS ρ f).inv.app V) ≫ m)
    (postcompBaseChangeOverMap_prodIsoApp B S hS τ hτ (spacesBaseChange B S hS τ) hρ θ hθ
      (spacesBaseChange B S hS ρ) ((spacesBaseChange B S hS f).functor.obj V))

/-- Under the inverse isomorphisms `R ⨯ (V ×_Y X) ≅ V ×_Y R` and `U ⨯ (V ×_Y X) ≅ V ×_Y U` the
morphism given by `θ` is `V ×_Y R ⟶ V ×_Y U`. -/
theorem postcompBaseChangeCompProdIso_inv_comp :
    (postcompBaseChangeCompProdIso B S hS ρ hρ f).inv ≫
        postcompBaseChangeCompOverMapNat B S hS τ hτ hρ θ hθ f =
      Functor.whiskerLeft (spacesBaseChange B S hS f).functor
          (prod.functor.map (etaleOverMap B S hS τ hτ hρ θ hθ)) ≫
        (postcompBaseChangeCompProdIso B S hS τ hτ f).inv :=
  (Iso.inv_comp_eq _).2
    (((Iso.eq_comp_inv _).2
      (postcompBaseChangeCompOverMapNat_prodIso B S hS τ hτ hρ θ hθ f)).trans
      (Category.assoc _ _ _))

/-! ### Sections -/

variable {A : Type w} [Category.{w'} A]

/-- Let `P` be a presheaf on the algebraic spaces étale over `X`. Under the isomorphisms with the
sections over the products, the restriction `P(V ×_Y U) ⟶ P(V ×_Y R)` is the restriction `P(U ⨯ (V
×_Y X)) ⟶ P(R ⨯ (V ×_Y X))` along `θ`. -/
theorem postcompBaseChangeCompSectionsIso_naturality (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A) :
    Functor.whiskerRight
          (NatTrans.op (postcompBaseChangeCompOverMapNat B S hS τ hτ hρ θ hθ f)) P ≫
        (postcompBaseChangeCompSectionsIso B S hS ρ hρ f P).hom =
      (postcompBaseChangeCompSectionsIso B S hS τ hτ f P).hom ≫
        Functor.whiskerLeft (spacesBaseChange B S hS f).functor.op
          (Functor.whiskerRight
            (NatTrans.op (prod.functor.map (etaleOverMap B S hS τ hτ hρ θ hθ))) P) := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  refine ((P.map_comp _ _).symm.trans ?_).trans (P.map_comp _ _)
  exact congrArg (fun m ↦ P.map (Quiver.Hom.op m))
    (congrFun (congrArg NatTrans.app
      (postcompBaseChangeCompProdIso_inv_comp B S hS τ hτ hρ θ hθ f)) V.unop)

/-- The equality of `postcompBaseChangeCompSectionsIso_naturality` for the schemes `V` étale over
`Y`. -/
theorem postcompBaseChangeChartSectionsIso_naturality (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A) :
    Functor.whiskerLeft (comparisonFunctor B S hS Y).op
          (Functor.whiskerRight
            (NatTrans.op (postcompBaseChangeCompOverMapNat B S hS τ hτ hρ θ hθ f)) P) ≫
        Functor.whiskerLeft (comparisonFunctor B S hS Y).op
          (postcompBaseChangeCompSectionsIso B S hS ρ hρ f P).hom =
      Functor.whiskerLeft (comparisonFunctor B S hS Y).op
          (postcompBaseChangeCompSectionsIso B S hS τ hτ f P).hom ≫
        Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
          (Functor.whiskerRight
            (NatTrans.op (prod.functor.map (etaleOverMap B S hS τ hτ hρ θ hθ))) P) :=
  congrArg (Functor.whiskerLeft (comparisonFunctor B S hS Y).op)
    (postcompBaseChangeCompSectionsIso_naturality B S hS τ hτ hρ θ hθ f P)

end AlgebraicGeometry.Space

end
