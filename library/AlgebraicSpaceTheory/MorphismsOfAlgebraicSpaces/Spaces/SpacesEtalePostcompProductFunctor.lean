/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtalePostcompProductFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtalePostcompProduct

/-!
# Base change along an étale morphism as a product

Let `τ : U ⟶ X` be an étale morphism of algebraic spaces. For an algebraic space `V` étale over `X`,
the fibre product `V ×_X U` is the product `U ⨯ V` in the category of algebraic spaces étale over
`X`, naturally in `V`. For a morphism `f : X ⟶ Y` and `V` étale over `Y` this gives `V ×_Y U ≅ U ⨯
(V ×_Y X)`. This is used in the proof of Stacks 03M8.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w w' u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X U Y : AlgebraicSpaces B S hS} (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom)
    (bc : SpacesBaseChange B S hS τ)

/-! ### Base change along `τ` -/

/-- The isomorphism `V ×_X U ≅ U ⨯ V` of algebraic spaces étale over `X`. -/
noncomputable def postcompBaseChangeProdIsoApp (V : SpacesEtale B S hS X) :
    (spacesEtalePostcomp B S hS τ hτ).obj (bc.functor.obj V) ≅
      etaleOverObj B S hS τ hτ ⨯ V :=
  IsLimit.conePointUniqueUpToIso (isLimitBinaryFanPostcompBaseChange B S hS τ hτ bc V)
    (limit.isLimit (pair (etaleOverObj B S hS τ hτ) V))

/-- The isomorphism `V ×_X U ≅ U ⨯ V` is compatible with the projections to `U`. -/
@[reassoc (attr := simp)]
theorem postcompBaseChangeProdIsoApp_hom_fst (V : SpacesEtale B S hS X) :
    (postcompBaseChangeProdIsoApp B S hS τ hτ bc V).hom ≫ prod.fst =
      postcompBaseChangeFst B S hS τ hτ bc V :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitBinaryFanPostcompBaseChange B S hS τ hτ bc V)
    (limit.isLimit (pair (etaleOverObj B S hS τ hτ) V)) ⟨WalkingPair.left⟩

/-- The isomorphism `V ×_X U ≅ U ⨯ V` is compatible with the projections to `V`. -/
@[reassoc (attr := simp)]
theorem postcompBaseChangeProdIsoApp_hom_snd (V : SpacesEtale B S hS X) :
    (postcompBaseChangeProdIsoApp B S hS τ hτ bc V).hom ≫ prod.snd =
      postcompBaseChangeSnd B S hS τ hτ bc V :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitBinaryFanPostcompBaseChange B S hS τ hτ bc V)
    (limit.isLimit (pair (etaleOverObj B S hS τ hτ) V)) ⟨WalkingPair.right⟩

/-- The isomorphism `V ×_X U ≅ U ⨯ V`, natural in `V`. -/
noncomputable def postcompBaseChangeProdIso :
    bc.functor ⋙ spacesEtalePostcomp B S hS τ hτ ≅
      prod.functor.obj (etaleOverObj B S hS τ hτ) :=
  NatIso.ofComponents (postcompBaseChangeProdIsoApp B S hS τ hτ bc) (fun {V V'} k ↦ by
    change (spacesEtalePostcomp B S hS τ hτ).map (bc.functor.map k) ≫
          (postcompBaseChangeProdIsoApp B S hS τ hτ bc V').hom =
        (postcompBaseChangeProdIsoApp B S hS τ hτ bc V).hom ≫
          prod.map (𝟙 (etaleOverObj B S hS τ hτ)) k
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, postcompBaseChangeProdIsoApp_hom_fst,
        postcompBaseChange_map_fst, prod.map_fst, Category.comp_id,
        postcompBaseChangeProdIsoApp_hom_fst]
    · rw [Category.assoc, Category.assoc, postcompBaseChangeProdIsoApp_hom_snd,
        postcompBaseChange_map_snd, prod.map_snd, ← Category.assoc,
        postcompBaseChangeProdIsoApp_hom_snd])

/-- Let `θ : R ⟶ U` be a morphism of algebraic spaces étale over `X`. Under the isomorphisms with
the products, the morphism `V ×_X R ⟶ V ×_X U` is `θ ⨯ 𝟙 V`. -/
theorem postcompBaseChangeOverMap_prodIsoApp {R : AlgebraicSpaces B S hS} {ρ : R ⟶ X}
    (hρ : IsEtale B S hS ρ.hom) (θ : R ⟶ U) (hθ : θ ≫ τ = ρ)
    (bcρ : SpacesBaseChange B S hS ρ) (V : SpacesEtale B S hS X) :
    postcompBaseChangeOverMap B S hS τ hτ hρ θ hθ bcρ bc V ≫
        (postcompBaseChangeProdIsoApp B S hS τ hτ bc V).hom =
      (postcompBaseChangeProdIsoApp B S hS ρ hρ bcρ V).hom ≫
        prod.map (etaleOverMap B S hS τ hτ hρ θ hθ) (𝟙 V) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, postcompBaseChangeProdIsoApp_hom_fst,
      postcompBaseChangeOverMap_fst, prod.map_fst, ← Category.assoc,
      postcompBaseChangeProdIsoApp_hom_fst]
  · rw [Category.assoc, Category.assoc, postcompBaseChangeProdIsoApp_hom_snd,
      postcompBaseChangeOverMap_snd, prod.map_snd, Category.comp_id,
      postcompBaseChangeProdIsoApp_hom_snd]

/-! ### Base change along a composite -/

variable (f : X ⟶ Y)

/-- The isomorphism `V ×_Y U ≅ U ⨯ (V ×_Y X)` of algebraic spaces étale over `X`, natural in `V`
étale over `Y`. -/
noncomputable def postcompBaseChangeCompProdIso :
    (spacesBaseChange B S hS (τ ≫ f)).functor ⋙ spacesEtalePostcomp B S hS τ hτ ≅
      (spacesBaseChange B S hS f).functor ⋙ prod.functor.obj (etaleOverObj B S hS τ hτ) :=
  Functor.isoWhiskerRight (spacesBaseChangeComp B S hS τ f).symm
      (spacesEtalePostcomp B S hS τ hτ) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (spacesBaseChange B S hS f).functor
      (postcompBaseChangeProdIso B S hS τ hτ (spacesBaseChange B S hS τ))

variable {A : Type w} [Category.{w'} A]

/-- Let `P` be a presheaf on the algebraic spaces étale over `X`. The isomorphism `P(V ×_Y U) ≅ P(U
⨯ (V ×_Y X))`, natural in `V` étale over `Y`. -/
noncomputable def postcompBaseChangeCompSectionsIso (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A) :
    ((spacesBaseChange B S hS (τ ≫ f)).functor ⋙
        spacesEtalePostcomp B S hS τ hτ).op ⋙ P ≅
      ((spacesBaseChange B S hS f).functor ⋙
        prod.functor.obj (etaleOverObj B S hS τ hτ)).op ⋙ P :=
  Functor.isoWhiskerRight
    (NatIso.op (postcompBaseChangeCompProdIso B S hS τ hτ f)).symm P

end AlgebraicGeometry.Space

end
