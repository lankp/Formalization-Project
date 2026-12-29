/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/ChangeOfBaseScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ExtensionEvaluation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable

/-!
# Change of base scheme for sheaves on a big fppf site

Let `g : S ⟶ S'` be a morphism of a big fppf site. Relocalization along `g` is the functor
`CategoryTheory.Over.map g` between the slices, and it is continuous for the localized
topologies, so it induces restriction of sheaves from the site over `S'` to the site over
`S` and, as its left adjoint, extension in the other direction. This file records how the
three operations act on representable sheaves and how a restricted sheaf is evaluated.

## Main results

* `CategoryTheory.OverShriek.isSheaf_relocalizePresheafFunctor_obj`: the presheaf-level
  relocalization of a sheaf is a sheaf, on any site whose localization at `S / S'` has a
  representable sheaf `h_{S/S'}`.
* `AlgebraicGeometry.Space.isAlgebraicSpace_relocalize`: the extension of an algebraic space
  over `S` along `g` is an algebraic space over `S'`, in the presheaf-level form.
* `AlgebraicGeometry.Space.isPullback_relocalize_atlas`: the extended atlas has the extended
  kernel pair.
* `AlgebraicGeometry.isIso_relocalizeOfRestricted` of
  `library/AlgebraicSpaceTheory/AlgebraicSpaces/Spaces/ExtensionEvaluation.lean`: the canonical map
  from the
  presheaf of factorizations to the extension of a sheaf is an isomorphism, for the big fppf
  site.

## Implementation notes

Representability of a sheaf is recorded by an isomorphism of its underlying presheaf with a
Yoneda presheaf, together with the representing object. Stating it this way rather than
through `CategoryTheory.Functor.IsRepresentable` keeps the representing object specified,
which is what the two results actually produce, and it means neither statement has to carry
a separately chosen subcanonical structure on the site.

Subcanonicity of the big fppf topology is nevertheless needed inside the proof of the
extension statement, to know that the target Yoneda presheaf is a sheaf. It is supplied by
`AlgebraicGeometry.BigFppfSite.subcanonical_topology`.

The extension is taken to be an arbitrary left adjoint of restriction rather than a chosen
one; left adjoints are unique up to canonical isomorphism, so the statement is about any of
them. The proof identifies the corepresenting object of `L.obj F` by hand, through the
Yoneda lemma for sheaves, rather than invoking a formula for the extension.

Part (3) is proved at the level of presheaves, for the presheaf-level relocalization
`CategoryTheory.OverShriek.relocalizePresheafFunctor` — written `Λ` in
`library/Preliminaries/SitesAndSheaves/Localization/RelocalizeRepresentable.lean` — and then
transported to `L`. That is the right place for it: `Λ` is a left adjoint of restriction on
presheaves, it preserves connected limits and representables, and it carries a sheaf to a sheaf,
so no sheafification intervenes and the three clauses of Stacks 025Y can be checked directly. The
transport is the identification of `Λ F` with `L F`, which is the relocalization analogue of
Stacks 03HT and holds for exactly the same reason: both corepresent maps out of `F` restricted
along `Over.map g`. The presheaf-level form is also the one the absolute separation properties
need, since `AlgebraicGeometry.Space.viewOverIntegers` is defined by `Λ`.

That `Λ G` is a sheaf is the only new input. It is obtained by recognising `Λ G` as the coproduct
presheaf of Stacks 03CD for the localization of the site over `S'` at the object `S / S'`: a
section over `A / S'` is a morphism `A ⟶ (S --g--> S')` together with a section of `G` over its
underlying morphism to `S`. The sheaf condition for that coproduct presheaf is
`CategoryTheory.OverShriek.isSheaf_presheaf`, whose two hypotheses are that `h_{S/S'}` is a sheaf
— here subcanonicity of the big fppf topology again — and that `G` pulled back to the iterated
slice is a sheaf, which holds because the iterated slice comparison is continuous.

The extension of a presentation is read off from the same identification of `L` with `Λ`, made into
an isomorphism `Λ F ≅ L F` natural in `F`: naturality is the transpose of the naturality of the
unit of `adj` under the presheaf-level adjunction `Λ ⊣ j^{-1}`. The extended atlas is then the
image under `Λ` of the original one, read through `Λ h_U ≅ h_{j U}` and transported along that
isomorphism. Its kernel pair is `AlgebraicGeometry.Space.isPullback_relocalize_atlas`; its two
projections are an étale equivalence relation by Stacks 0262 part (1) applied to the extended
kernel pair, `j = Over.map g` leaving the underlying morphisms of schemes — hence their étaleness —
unchanged; it is surjective and étale by the same transport as in
`AlgebraicGeometry.Space.isAlgebraicSpace_relocalize`; and it is a coequalizer because `L`, a left
adjoint, preserves the coequalizer which Stacks 0262 part (3) provides over `S`.

## References

* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {S S' : C} (g : S ⟶ S')

/-- Sections of `Λ G` over `A / S'` are pairs consisting of a morphism `A ⟶ (S --g--> S')` of
`C/S'` and a section of `G` over its underlying morphism `A.left ⟶ S`; that is, `Λ G` is the
coproduct presheaf of Stacks 03CD for the localization of `C/S'` at the object `S/S'`. -/
private def relocalizeCoproductEquiv (G : (Over S)ᵒᵖ ⥤ Type v) (A : Over S') :
    (presheaf (U := Over.mk g)
        ((Over.mk g).iteratedSliceForward.op ⋙ G)).obj (Opposite.op A) ≃
      ((relocalizePresheafFunctor g).obj G).obj (Opposite.op A) := by
  dsimp [presheaf, relocalizePresheafFunctor, fiberFunctor, fiber, presheafFunctorToOver,
    presheafToYoneda]
  change (Σ φ : A ⟶ Over.mk g, G.obj (Opposite.op (Over.mk φ.left))) ≃
    {p : Σ ψ : A.left ⟶ S, G.obj (Opposite.op (Over.mk ψ)) // p.1 ≫ g = A.hom}
  exact
    { toFun := fun x => ⟨⟨x.1.left, x.2⟩, x.1.w⟩
      invFun := fun x => ⟨Over.homMk x.1.1 x.2, x.1.2⟩
      left_inv := by
        rintro ⟨φ, s⟩
        congr 1
      right_inv := by
        rintro ⟨⟨ψ, s⟩, h⟩
        apply Subtype.ext
        congr 1 }

/-- `relocalizeCoproductEquiv`, as an isomorphism of presheaves on `C/S'`. -/
private def relocalizeCoproductIso (G : (Over S)ᵒᵖ ⥤ Type v) :
    presheaf (U := Over.mk g) ((Over.mk g).iteratedSliceForward.op ⋙ G) ≅
      (relocalizePresheafFunctor g).obj G :=
  NatIso.ofComponents (fun A => (relocalizeCoproductEquiv g G A.unop).toIso)
    (by intro A A' f; ext p; rcases p with ⟨φ, s⟩; rfl)

/-- **The presheaf-level relocalization of a sheaf is a sheaf.**  If `h_{(S --g--> S')}` is a
sheaf on the localized site `C/S'` — for instance because the topology is subcanonical — and `G`
is a sheaf on `C/S`, then `Λ G` is a sheaf on `C/S'`.

Under `relocalizeCoproductIso`, `Λ G` is the coproduct presheaf of Stacks 03CD for the
localization of `C/S'` at `S/S'`, whose sheaf condition is
`CategoryTheory.OverShriek.isSheaf_presheaf`; the restriction of `G` to the iterated slice is a
sheaf because the iterated slice comparison is continuous. -/
@[sga "3 IV 4.5.2" "Sheaf clause"]
theorem isSheaf_relocalizePresheafFunctor_obj (J : GrothendieckTopology C)
    (G : (Over S)ᵒᵖ ⥤ Type v)
    (hg : Presieve.IsSheaf (J.over S') (yoneda.obj (Over.mk g)))
    (hG : Presheaf.IsSheaf (J.over S) G) :
    Presheaf.IsSheaf (J.over S') ((relocalizePresheafFunctor g).obj G) := by
  have _ : (Over.mk g).iteratedSliceForward.IsContinuous
      ((J.over S').over (Over.mk g)) (J.over S) :=
    show (Over.mk g).iteratedSliceForward.IsContinuous
      ((J.over S').over (Over.mk g)) (J.over (Over.mk g).left) from inferInstance
  have hG' : Presheaf.IsSheaf ((J.over S').over (Over.mk g))
      ((Over.mk g).iteratedSliceForward.op ⋙ G) :=
    (Over.mk g).iteratedSliceForward.op_comp_isSheaf
      ((J.over S').over (Over.mk g)) (J.over S) ⟨G, hG⟩
  exact (Presheaf.isSheaf_of_iso_iff (relocalizeCoproductIso g G)).1
    ((isSheaf_iff_isSheaf_of_type _ _).2
      (isSheaf_presheaf (J.over S') _ hg ((isSheaf_iff_isSheaf_of_type _ _).1 hG')))

end CategoryTheory.OverShriek

namespace AlgebraicGeometry

open CategoryTheory.OverShriek

namespace Space

/-- The presheaf-level relocalization of a sheaf on the big fppf site over `S` is a sheaf on the
big fppf site over `S'`, the topology of the site being subcanonical
(`AlgebraicGeometry.BigFppfSite.subcanonical_topology`). -/
theorem isSheaf_relocalize (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    (F : (BigFppfOver B (B.inclusion.obj S) S.property)ᵒᵖ ⥤ Type u)
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B (B.inclusion.obj S) S.property) F) :
    Presheaf.IsSheaf (BigFppfOver.topology B (B.inclusion.obj S') S'.property)
      ((relocalizePresheafFunctor g).obj F) := by
  have _ : B.topology.Subcanonical := BigFppfSite.subcanonical_topology B
  have _ : (B.topology.over S').Subcanonical := inferInstance
  exact isSheaf_relocalizePresheafFunctor_obj g B.topology F
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _) hF

/-- A property of the atlas that is stable under isomorphisms passes from `q : h_U ⟶ F` to its
extension `h_{j U} ≅ Λ h_U ⟶ Λ F`. -/
private theorem presheaf_relocalize_atlas (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso]
    {F : (BigFppfOver B (B.inclusion.obj S) S.property)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B (B.inclusion.obj S) S.property} {q : yoneda.obj U ⟶ F}
    (hq : (MorphismProperty.inverseImage Q
      (BigFppfOver.toScheme B (B.inclusion.obj S) S.property)).presheaf q) :
    (MorphismProperty.inverseImage Q
      (BigFppfOver.toScheme B (B.inclusion.obj S') S'.property)).presheaf
        (((relocalizeYonedaIso g).app U).inv ≫ (relocalizePresheafFunctor g).map q) :=
  MorphismProperty.RespectsIso.precomp _ _ _
    (@presheaf_map_relocalize _ _ _ _ g _ _
      (MorphismProperty.RespectsIso.inverseImage _ _) (fun _ hk => hk) _ _ _ hq)

/-- **Stacks 03I4, part (3), at the presheaf level.**  The relocalization of an algebraic space
over `S` along `g : S ⟶ S'` is an algebraic space over `S'`.

The three conditions are checked separately.  The relocalization of a sheaf is a sheaf
(`AlgebraicGeometry.Space.isSheaf_relocalize`).  The diagonal is representable because every
morphism from a representable presheaf into `Λ F` is `Λ` of a morphism from a representable
presheaf (`CategoryTheory.OverShriek.exists_eq_relocalizeYonedaFactorIso_comp`), which is
representable by the representability of the diagonal of `F`, and because `Λ` carries
representable morphisms to representable morphisms
(`CategoryTheory.OverShriek.presheaf_map_relocalize`).  The atlas is the image under `Λ` of the
atlas of `F`, read through the comparison `Λ h_U ≅ h_{j U}`; it is surjective and étale by the
same transport, since `j = Over.map g` does not change the underlying morphism of schemes. -/
theorem isAlgebraicSpace_relocalize (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    (F : (BigFppfOver B (B.inclusion.obj S) S.property)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B (B.inclusion.obj S) S.property F) :
    IsAlgebraicSpace B (B.inclusion.obj S') S'.property
      ((relocalizePresheafFunctor g).obj F) := by
  classical
  refine ⟨isSheaf_relocalize B S S' g F hF.isSheaf, ?_, ?_⟩
  · have _ : HasBinaryProducts (BigFppfOver B (B.inclusion.obj S) S.property) :=
      Over.ConstructProducts.over_binaryProduct_of_pullback
    have _ : HasBinaryProducts (BigFppfOver B (B.inclusion.obj S') S'.property) :=
      Over.ConstructProducts.over_binaryProduct_of_pullback
    apply Functor.relativelyRepresentable.diag_of_map_from_obj
    intro W e
    obtain ⟨ψ, h, σ, hσ⟩ := exists_eq_relocalizeYonedaFactorIso_comp g e
    have hrepσ : yoneda.relativelyRepresentable σ :=
      Functor.relativelyRepresentable.of_diag hF.diagonal_representable σ
    have hpre : (MorphismProperty.inverseImage (⊤ : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (B.inclusion.obj S) S.property)).presheaf σ :=
      ⟨hrepσ, fun _ _ _ _ _ _ => trivial⟩
    have hext := presheaf_map_relocalize g
      (P₁ := MorphismProperty.inverseImage (⊤ : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (B.inclusion.obj S) S.property))
      (P₂ := MorphismProperty.inverseImage (⊤ : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (B.inclusion.obj S') S'.property))
      (fun _ _ => trivial) hpre
    rw [hσ]
    exact MorphismProperty.RespectsIso.precomp yoneda.relativelyRepresentable _ _ hext.1
  · have _ : MorphismProperty.RespectsIso
        (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have _ : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    obtain ⟨U, q, hqSurj, hqEtale⟩ := hF.exists_atlas
    refine ⟨(Over.map g).obj U,
      ((relocalizeYonedaIso g).app U).inv ≫ (relocalizePresheafFunctor g).map q, ?_, ?_⟩
    · exact presheaf_relocalize_atlas B S S' g _ hqSurj
    · exact presheaf_relocalize_atlas B S S' g _ hqEtale

/-- **Stacks 03I4, part (3): the extended atlas has the extended kernel pair.**  If `R` is the
fibre product of an atlas `q : h_U ⟶ F` with itself over `S`, then `j R` is the fibre product
with itself of the extended atlas `h_{j U} ⟶ Λ F` over `S'`, along the images under
`j = Over.map g` of the two projections.  In particular those projections have the same
underlying morphisms of schemes as the original ones, so a property of them is inherited.

`Λ` preserves fibre products, `WalkingCospan` being connected
(`CategoryTheory.OverShriek.preservesLimitsOfShape_relocalizePresheafFunctor`), and the
comparison `Λ h_Z ≅ h_{j Z}` is natural in `Z`. -/
theorem isPullback_relocalize_atlas (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    {F : (BigFppfOver B (B.inclusion.obj S) S.property)ᵒᵖ ⥤ Type u}
    {U R : BigFppfOver B (B.inclusion.obj S) S.property} {q : yoneda.obj U ⟶ F}
    {r₁ r₂ : R ⟶ U} (h : IsPullback (yoneda.map r₁) (yoneda.map r₂) q q) :
    IsPullback (yoneda.map ((Over.map g).map r₁)) (yoneda.map ((Over.map g).map r₂))
      (((relocalizeYonedaIso g).app U).inv ≫ (relocalizePresheafFunctor g).map q)
      (((relocalizeYonedaIso g).app U).inv ≫ (relocalizePresheafFunctor g).map q) :=
  (h.map (relocalizePresheafFunctor g)).of_iso ((relocalizeYonedaIso g).app R)
    ((relocalizeYonedaIso g).app U) ((relocalizeYonedaIso g).app U) (Iso.refl _)
    ((relocalizeYonedaIso g).hom.naturality r₁) ((relocalizeYonedaIso g).hom.naturality r₂)
    (by simp) (by simp)

end Space

end AlgebraicGeometry

/-! ### Evaluation of a restricted sheaf

Restriction along the relocalization functor `CategoryTheory.Over.map g` is its inverse
image operation on sheaves, so a restricted sheaf is evaluated at `T / S` by evaluating the
original sheaf at the composite `T / S'`. That is Mathlib's general evaluation formula for
restriction along a continuous functor; its instance for the big fppf site is
`AlgebraicGeometry.Space.restrict_eval` above. -/

add_to_stacks 03I4 "restriction_evaluation"
  CategoryTheory.Functor.sheafPushforwardContinuous_obj_obj_obj

end
