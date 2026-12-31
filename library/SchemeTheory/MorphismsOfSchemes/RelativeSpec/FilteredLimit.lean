/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpec/FilteredLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.UniversalProperty
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative spectrum of a directed colimit of algebras

Let `f : X ⟶ S` be an affine morphism such that `f_* 𝒪_X` is the colimit of a directed system `F` of
quasi-coherent algebras. Then `X` is the limit of the relative spectra of the `F i`.

## Main definitions

* `DCAG.RelativeSpec.affineDiagram`: the inverse system of the relative spectra of a system of
  quasi-coherent algebras.
* `DCAG.RelativeSpec.affineDiagramIso`: the algebras of its terms are the given ones.

## Main results

* `DCAG.RelativeSpec.exists_isLimit_leftOp_of_isColimit`: a contravariant functor that is bijective
  on the morphisms into the objects concerned takes a colimit to a limit.
* `DCAG.RelativeSpec.bijective_map_pushforwardAlgebraFunctor`: the functor `X ↦ f_* 𝒪_X` is
  bijective on morphisms to a scheme affine over `S`.
* `DCAG.RelativeSpec.exists_isLimit_of_isColimit_pushforwardAlgebra`: `X` is the limit of schemes
  affine over `S` with algebras `F i`.

## References

* [Stacks Project, Tag 01LW](https://stacks.math.columbia.edu/tag/01LW)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AffineAlgebraEquivalence

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace DCAG.RelativeSpec

/-! ### An abstract limit criterion -/

section Abstract

variable {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
  {J : Type u₃} [Category.{v₃} J]

variable (P : Cᵒᵖ ⥤ A) (K : J ⥤ Cᵒᵖ) (L : C) {G : J ⥤ A} (e : K ⋙ P ≅ G)
  (t : G ⟶ (Functor.const J).obj (P.obj (op L)))

/-- If `P` is bijective on the morphisms from `L` to the objects of `K`, a cocone over `K ⋙ P` with
vertex `P.obj (op L)` comes from a cone over `K.leftOp` with vertex `L`. -/
private theorem exists_cone_leftOp
    (hK : ∀ j : J, Function.Bijective fun h : L ⟶ (K.obj j).unop ↦ P.map h.op) :
    ∃ π : (Functor.const Jᵒᵖ).obj L ⟶ K.leftOp,
      ∀ j : J, P.map (π.app (op j)).op = e.hom.app j ≫ t.app j := by
  choose leg hleg using fun j ↦ (hK j).2 (e.hom.app j ≫ t.app j)
  beta_reduce at hleg
  refine ⟨{ app := fun i ↦ leg i.unop
            naturality := fun i j g ↦ (Category.id_comp _).trans ((hK j.unop).1 ?_) }, hleg⟩
  have hmap : P.map (K.leftOp.map g).op = (K ⋙ P).map g.unop := rfl
  have ht : G.map g.unop ≫ t.app i.unop = t.app j.unop :=
    (t.naturality g.unop).trans (Category.comp_id _)
  change P.map (leg j.unop).op = P.map (leg i.unop ≫ K.leftOp.map g).op
  rw [op_comp, P.map_comp, hmap, hleg, hleg, ← Category.assoc, e.hom.naturality g.unop,
    Category.assoc, ht]

/-- A cone over `K.leftOp` with vertex `L` gives a cocone over `G` with vertex `P.obj (op L)`. -/
private def coconeOfConeLeftOp (s : Cone K.leftOp) : Cocone G where
  pt := P.obj (op s.pt)
  ι := e.inv ≫
    { app := fun j ↦ P.map (s.π.app (op j)).op
      naturality := fun a b k ↦ by
        have hs : s.π.app (op a) = s.π.app (op b) ≫ K.leftOp.map k.op :=
          (Category.id_comp _).symm.trans (s.π.naturality k.op)
        have hmap : P.map (K.leftOp.map k.op).op = (K ⋙ P).map k := rfl
        rw [hs, op_comp, P.map_comp, hmap]
        exact (Category.comp_id _).symm }

/-- **A contravariant functor takes a colimit to a limit.** Let `P : Cᵒᵖ ⥤ A` be bijective on the
morphisms into the objects of a diagram `K` and into `L`. If `P.obj (op L)` is the colimit of
`K ⋙ P`, then `L` is the limit of `K.leftOp`, and `P` sends the projections to the inclusions of the
colimit. -/
theorem exists_isLimit_leftOp_of_isColimit
    (ht : IsColimit (Cocone.mk (P.obj (op L)) t))
    (hK : ∀ (Q : C) (j : J), Function.Bijective fun h : Q ⟶ (K.obj j).unop ↦ P.map h.op)
    (hL : ∀ Q : C, Function.Bijective fun h : Q ⟶ L ↦ P.map h.op) :
    ∃ π : (Functor.const Jᵒᵖ).obj L ⟶ K.leftOp, Nonempty (IsLimit (Cone.mk L π)) ∧
      ∀ j : J, P.map (π.app (op j)).op = e.hom.app j ≫ t.app j := by
  obtain ⟨π, hπ⟩ := exists_cone_leftOp P K L e t (hK L)
  refine ⟨π, ⟨IsLimit.ofExistsUnique fun s ↦ ?_⟩, hπ⟩
  obtain ⟨m, hm⟩ := (hL s.pt).2 (ht.desc (coconeOfConeLeftOp P K e s))
  beta_reduce at hm
  refine ⟨m, fun i ↦ (hK s.pt i.unop).1 ?_, fun y hy ↦ (hL s.pt).1 ?_⟩
  · change P.map (m ≫ π.app i).op = P.map (s.π.app i).op
    rw [op_comp, P.map_comp, hm]
    exact (congrArg (· ≫ _) (hπ i.unop)).trans ((Category.assoc _ _ _).trans
      ((congrArg (e.hom.app i.unop ≫ ·) (ht.fac _ i.unop)).trans
        (Iso.hom_inv_id_app_assoc e i.unop _)))
  · change P.map y.op = P.map m.op
    rw [hm]
    refine ht.uniq (coconeOfConeLeftOp P K e s) (P.map y.op) fun j ↦ ?_
    change t.app j ≫ P.map y.op = e.inv.app j ≫ P.map (s.π.app (op j)).op
    rw [← hy (op j), op_comp, P.map_comp]
    exact ((congrArg (fun k ↦ e.inv.app j ≫ k ≫ P.map y.op) (hπ j)).trans
      ((congrArg (e.inv.app j ≫ ·) (Category.assoc _ _ _)).trans
        (Iso.inv_hom_id_app_assoc e j _))).symm

end Abstract

/-! ### The universal property as a bijection -/

/-- For `Z` affine over `S` and any scheme `Q` over `S`, the functor `X ↦ f_* 𝒪_X` is bijective on
the morphisms `Q ⟶ Z` over `S`. -/
@[ega "IV 21.12.1" "more general", sga "3 III 0.1.7" "partial"]
theorem bijective_map_pushforwardAlgebraFunctor {S : Scheme.{u}} (Q Z : Over S)
    [IsAffineHom Z.hom] :
    Function.Bijective fun h : Q ⟶ Z ↦ (pushforwardAlgebraFunctor S).map h.op :=
  (funext fun h ↦ (overHomEquivAlgebraHom_apply h).symm :
      (fun h : Q ⟶ Z ↦ (pushforwardAlgebraFunctor S).map h.op) =
        overHomEquivAlgebraHom Q Z) ▸ (overHomEquivAlgebraHom Q Z).bijective

/-! ### The inverse system attached to a system of quasi-coherent algebras -/

section Diagram

variable {S : Scheme.{u}} {J : Type u} [Category.{u} J] (F : J ⥤ AlgebraSheaf S)
  (hF : ∀ j, (F.obj j).IsQuasicoherent)

/-- The inverse system of relative spectra of a system `F` of quasi-coherent algebras, as a functor
to the opposite of the category of schemes over `S`. -/
@[sga "3 VIB 10.0" "partial"]
def affineDiagram : J ⥤ (Over S)ᵒᵖ :=
  ObjectProperty.lift _ F hF ⋙ (affineQuasicoherentEquivalence S).inverse ⋙
    (IsAffineHomOver S).ι.op

/-- The terms of `affineDiagram F hF` are affine over `S`. -/
instance isAffineHom_affineDiagram (j : J) :
    IsAffineHom ((affineDiagram F hF).obj j).unop.hom :=
  (((ObjectProperty.lift _ F hF ⋙
    (affineQuasicoherentEquivalence S).inverse).obj j).unop).property

/-- The terms of the inverse system `(affineDiagram F hF).leftOp` are affine over `S`. -/
theorem isAffineHom_affineDiagram_leftOp (i : Jᵒᵖ) :
    IsAffineHom ((affineDiagram F hF).leftOp.obj i).hom :=
  isAffineHom_affineDiagram F hF i.unop

/-- The algebras of the terms of `affineDiagram F hF` are the algebras `F j`. -/
def affineDiagramIso : affineDiagram F hF ⋙ pushforwardAlgebraFunctor S ≅ F :=
  Functor.isoWhiskerLeft (ObjectProperty.lift _ F hF)
    (Functor.isoWhiskerRight (affineQuasicoherentEquivalence S).counitIso
      (IsQuasicoherentAlgebra S).ι)

/-- The inverse system of schemes underlying `affineDiagram F hF`. -/
@[ega "IV 8.2.2" "partial"]
def affineDiagramScheme : Jᵒᵖ ⥤ Scheme.{u} := (affineDiagram F hF).leftOp ⋙ Over.forget S

/-- The morphisms from the terms of `affineDiagramScheme F hF` to `S`. -/
def affineDiagramToBase : affineDiagramScheme F hF ⟶ (Functor.const Jᵒᵖ).obj S where
  app i := ((affineDiagram F hF).leftOp.obj i).hom
  naturality _ _ _ := (Over.w _).trans (Category.comp_id _).symm

end Diagram

/-! ### Relative spectra of a directed colimit of quasi-coherent algebras -/

/-- Let `f : X ⟶ S` be an affine morphism such that `f_* 𝒪_X` is the colimit of a directed system
`F` of quasi-coherent algebras. Then `X` is the limit of an inverse system of schemes affine over
`S` with affine transition morphisms and with algebras `F i`. -/
@[sga "3 VIB 10.0" "For an affine f", sga "3 VIB 3.8"]
theorem exists_isLimit_of_isColimit_pushforwardAlgebra {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffineHom f] {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (F : I ⥤ AlgebraSheaf S)
    (t : F ⟶ (Functor.const I).obj (pushforwardAlgebra f))
    (ht : IsColimit (Cocone.mk (pushforwardAlgebra f) t))
    (hF : ∀ i, (F.obj i).IsQuasicoherent) :
    ∃ (D : Iᵒᵖ ⥤ Scheme.{u}) (st : D ⟶ (Functor.const Iᵒᵖ).obj S)
      (π : (Functor.const Iᵒᵖ).obj X ⟶ D) (_ : IsLimit (Cone.mk X π)),
      (∀ i, π.app i ≫ st.app i = f) ∧
      (∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g)) ∧
      (∀ i, IsAffineHom (st.app i)) ∧
      (∀ i, Nonempty (pushforwardAlgebra (st.app i) ≅ F.obj i.unop)) := by
  have : IsConnected I := IsFiltered.isConnected I
  have : IsAffineHom (Over.mk f : Over S).hom := inferInstanceAs (IsAffineHom f)
  obtain ⟨π, ⟨hπ⟩, -⟩ := exists_isLimit_leftOp_of_isColimit (pushforwardAlgebraFunctor S)
    (affineDiagram F hF) (Over.mk f) (affineDiagramIso F hF) t ht
    (fun Q j ↦ bijective_map_pushforwardAlgebraFunctor Q ((affineDiagram F hF).obj j).unop)
    (fun Q ↦ bijective_map_pushforwardAlgebraFunctor Q (Over.mk f))
  refine ⟨affineDiagramScheme F hF, affineDiagramToBase F hF,
    ((Over.forget S).mapCone (Cone.mk (Over.mk f) π)).π,
    isLimitOfPreserves (Over.forget S) hπ, fun i ↦ Over.w _, ?_,
    fun i ↦ isAffineHom_affineDiagram_leftOp F hF i,
    fun i ↦ ⟨(affineDiagramIso F hF).app i.unop⟩⟩
  intro i j g
  have hj : IsAffineHom ((affineDiagram F hF).leftOp.obj j).hom :=
    isAffineHom_affineDiagram_leftOp F hF j
  have hw : ((affineDiagram F hF).leftOp.map g).left ≫
      ((affineDiagram F hF).leftOp.obj j).hom = ((affineDiagram F hF).leftOp.obj i).hom :=
    Over.w _
  have h1 : IsAffineHom (((affineDiagram F hF).leftOp.map g).left ≫
      ((affineDiagram F hF).leftOp.obj j).hom) := by
    rw [hw]; exact isAffineHom_affineDiagram_leftOp F hF i
  have hsep : IsSeparated ((affineDiagram F hF).leftOp.obj j).hom :=
    IsSeparated.of_isAffineHom _
  exact MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) _
    ((affineDiagram F hF).leftOp.obj j).hom hsep h1

end DCAG.RelativeSpec
