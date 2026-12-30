/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InvertibleRankOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.ModulesOnSites.LocallyRingedSites.LocalUnitConditions
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Invertible modules and locally free modules of rank one on a ringed site

Let `(Sh(C), O)` be the ringed topos of a ringed site. A sheaf of `O`-modules which is locally
free of rank one is invertible, with no hypothesis on the site. On a locally ringed site the
converse holds as well, and without local ringedness it fails: the one-object site carrying a
Dedekind domain with nontrivial class group has an invertible module of no rank.

## Main results

* `AlgebraicGeometry.RingedSite.isInvertible_of_isFiniteLocallyFreeOfRank_one`: a module of
  rank one is invertible.

## Implementation notes

Invertibility is `DCAG.SheafOfModules.IsInvertible`, the condition of Tag 01CS that tensoring
is an equivalence; rank one is
`AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank _ _ 1`, the covering-family condition of
Tag 0409 imposed over every object of the site; and local ringedness is
`AlgebraicGeometry.RingedSite.IsLocallyRinged`, the pair of conditions of Tag 04EU.

The unconditional direction constructs the evaluation pairing against the internal Hom
`Hom_O(L, O)` of Tag 03EM and checks that it is bijective over every member of a trivializing
covering, which makes it invertible after sheafification. The required sheafification instances
are produced from the essentially small model of the site, so the statement needs no hypothesis
beyond the site itself.

The converse does not go through the projector matrices of the source proof. From invertibility
one gets `N` with `L ⊗_O N ≅ O` (Tag 0B8K), lifts `1` locally to a finite sum `∑ s_i ⊗ t_i`, and
the local-unit criterion of Tag 04ES — which is where local ringedness enters — produces a
covering on which one pairing `⟨s_i, t_i⟩` is a unit. Rescaling `s_i` by that unit gives a
section of `L` by which multiplication is bijective over the whole slice site, hence a
trivialization.

Two spellings of the structure sheaf of rings. `DCAG.SheafOfModules.Tensor.ringSheaf X.O` has
as underlying presheaf `X.O.obj` composed with `forget₂ CommRingCat RingCat`, and
`DCAG.ringPresheaf X.O.obj` is the reducible abbreviation for that same composition. The sections of
a sheaf of modules are modules over the first spelling, while the internal Hom of Tag 03EM and
the slice-site scalars `ORestr` of Tag 03EH are stated at the second, and instance search does
not cross from one to the other: it unfolds only reducible
definitions, and neither `Tensor.ringSheaf` nor `ORestr` is one. Both are made to unfold here
instead, which is what lets every statement below name the sheaf of modules by its canonical
`L.val` and its scalars by `DCAG.ringPresheaf X.O.obj`, with no local re-spelling of either and no
`map_smul` of its own for a section of the internal Hom.

Local bijectivity of a composite with an isomorphism is a separate matter, and is stated here as
the closed lemma `isLocallyBijective_comp_of_isIso`. Mathlib derives `IsLocallyInjective` and
`IsLocallySurjective` from `IsIso`, but that derivation does not fire at the concrete second
factor of `exists_cover_generatorSections` — an image of a morphism of sheaves of modules under
two functors — even with `IsIso` for it in the local context as an instance; abstracting the two
morphisms to variables is what makes it fire.

Universes. The objects of the site, its morphisms and the sections of the structure sheaf are
independent for the unconditional direction, where the sections only have to be large enough to
hold the internal Hom. The equivalence puts the morphisms and the sections in one universe,
because the local-unit criterion of Tag 04ES is stated for a structure sheaf whose sections lie
in the morphism universe of the site.

## References

* [Stacks Project, Tag 0B8Q](https://stacks.math.columbia.edu/tag/0B8Q)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
* [Stacks Project, Tag 04ES](https://stacks.math.columbia.edu/tag/04ES)
* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace AlgebraicGeometry.RingedSite

attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf
attribute [local implicit_reducible] ORestr

private noncomputable def unitCofanFinOneColimit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} :
    IsColimit (Cofan.mk (SheafOfModules.unit R)
      (fun _ : Fin 1 => 𝟙 (SheafOfModules.unit R))) := by
  refine Cofan.IsColimit.mk _ (fun s => s.inj 0) ?_ ?_
  · intro s j
    fin_cases j
    simp
  · intro s m hm
    simpa using hm 0

/-- A presentation as a coproduct of one copy of the unit module is an
isomorphism with the unit. -/
private noncomputable def locallyFreeRankOneIso
    (X : AlgebraicGeometry.RingedSite.{u, v, w})
    (V : X.C) (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ι : ∀ _ : Fin 1,
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) ⟶ F.over V)
    (hι : Nonempty (IsColimit (Cofan.mk (F.over V) ι))) :
    F.over V ≅ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) := by
  let hc := unitCofanFinOneColimit (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)
  exact (hc.coconePointUniqueUpToIso (Classical.choice hι)).symm

private theorem exists_cover_localUnit
    (X : AlgebraicGeometry.RingedSite.{u, v, w})
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hL : AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank X L 1)
    (U : X.C) :
    ∃ (I : Type (max u v)) (V : I → X.C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ X.J U ∧
        ∀ i, Nonempty (L.over (V i) ≅
          SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (V i))) := by
  obtain ⟨I, V, f, hcov, hfree⟩ := hL U
  refine ⟨I, V, f, hcov, fun i => ⟨locallyFreeRankOneIso X (V i) L (hfree i).choose
    (hfree i).choose_spec⟩⟩

private noncomputable def dualEvaluation
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    L.val ⊗ internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val ⟶
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val := by
  let D := internalHom X.O.obj L.val
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val
  refine PresheafOfModules.Hom.mk (fun U =>
    ModuleCat.MonoidalCategory.tensorLift
      (fun (x : L.val.obj U) a =>
        (a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x)
      (by intros; exact map_add _ _ _)
      (by intro c x a; exact map_smul _ _ _)
      (by intros; rfl)
      (by
        intro r x a
        change (show (DCAG.ringPresheaf X.O.obj).obj U from (X.O.obj.map (𝟙 U.unop).op).hom r) *
          (show (DCAG.ringPresheaf X.O.obj).obj U from
            (a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x) =
          (show (DCAG.ringPresheaf X.O.obj).obj U from r) *
            (show (DCAG.ringPresheaf X.O.obj).obj U from
              (a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x)
        simp)) ?_
  intro U V f
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x a
  change (a.app (Opposite.op (Over.mk (𝟙 V.unop ≫ f.unop)))).hom
    (L.val.map f x) =
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val.map f
      ((a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x)
  rw [Category.id_comp]
  exact PresheafOfModules.naturality_apply a
    (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 U.unop)).op x

private theorem unitHom_ext_of_isTerminal
    {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
    {M : PresheafOfModules.{w} R} {U : C} (hU : IsTerminal U)
    (f g : PresheafOfModules.unit R ⟶ M)
    (h : f.app (Opposite.op U) (1 : R.obj (Opposite.op U)) =
      g.app (Opposite.op U) (1 : R.obj (Opposite.op U))) : f = g := by
  apply M.unitHomEquiv.injective
  apply Subtype.ext
  funext V
  have hf := (M.unitHomEquiv f).property (hU.from V.unop).op
  have hg := (M.unitHomEquiv g).property (hU.from V.unop).op
  exact hf.symm.trans ((congrArg _ h).trans hg)

private noncomputable def localDualEquiv
    (X : AlgebraicGeometry.RingedSite.{u, v, w})
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (U : X.C)
    (e : L.over U ≅ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) :
    (internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val).obj (Opposite.op U)
      ≃ₗ[(DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)] (DCAG.ringPresheaf X.O.obj).obj
          (Opposite.op U) := by
  let T : (Over U)ᵒᵖ := Opposite.op (Over.mk (𝟙 U))
  let φ : (internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val).obj (Opposite.op U)
      →ₗ[(DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)] (DCAG.ringPresheaf X.O.obj).obj
          (Opposite.op U) :=
    { toFun := fun a => a.app T (e.inv.val.app T
        (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)))
      map_add' := by intros; rfl
      map_smul' := by
        intro r a
        change (show (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) from
          (X.O.obj.map (𝟙 U).op).hom r) * _ = _
        simp
        rfl }
  apply LinearEquiv.ofBijective φ
  constructor
  · intro a b hab
    have : IsIso e.inv.val := (SheafOfModules.forget _).map_isIso e.inv
    apply (cancel_epi e.inv.val).mp
    exact unitHom_ext_of_isTerminal (Over.mkIdTerminal (X := U)) _ _ hab
  · intro r
    refine ⟨smulHom X.O.obj L.val
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val U r e.hom.val, ?_⟩
    have he : e.hom.val.app T (e.inv.val.app T
          (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U))) =
        (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)) :=
      ConcreteCategory.congr_hom
        (congrArg
          (fun f : SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) ⟶
            SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) =>
              f.val.app T)
          e.inv_hom_id)
        (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U))
    change (show (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) from
        (X.O.obj.map (𝟙 U).op).hom r) *
      (show (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) from e.hom.val.app T (e.inv.val.app T
        (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)))) = r
    rw [he]
    simp

private theorem dualEvaluation_bijective
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (U : X.C)
    (e : L.over U ≅ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) :
    Function.Bijective ((dualEvaluation X L).app (Opposite.op U)) := by
  let T : (Over U)ᵒᵖ := Opposite.op (Over.mk (𝟙 U))
  let eL : (L.val.obj (Opposite.op U)) ≃ₗ[(DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)]
      (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) :=
    ((SheafOfModules.evaluation ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) T).mapIso
      e).toLinearEquiv
  let eD := localDualEquiv X L U e
  let E := (TensorProduct.congr eL eD).trans (TensorProduct.lid _ _)
  have h : ((dualEvaluation X L).app (Opposite.op U)).hom = E.toLinearMap := by
    apply TensorProduct.ext
    ext x a
    change a.app T x =
      (show (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) from eL x) * eD a
    have hx : x = eL x • eL.symm 1 := by
      rw [← map_smul]
      simp
    exact (congrArg (a.app T) hx).trans (map_smul _ _ _)
  change Function.Bijective ((dualEvaluation X L).app (Opposite.op U)).hom
  rw [h]
  exact E.bijective

noncomputable local instance (X : AlgebraicGeometry.RingedSite.{u, v, max u v w}) :
    HasSheafify X.J AddCommGrpCat.{max u v w} := by
  let : EssentiallySmall.{max u v w} X.C := essentiallySmallSelf X.C
  let : SmallCategory (SmallModel.{max u v w} X.C) := smallCategorySmallModel X.C
  let K : GrothendieckTopology (SmallModel.{max u v w} X.C) :=
    (equivSmallModel.{max u v w} X.C).inverse.inducedTopology X.J
  have : HasSheafify K AddCommGrpCat.{max u v w} := inferInstance
  exact hasSheafifyEssentiallySmallSite.{v, max u v w, u, (max u v w)+1, max u v w}
    X.J AddCommGrpCat.{max u v w}

local instance (X : AlgebraicGeometry.RingedSite.{u, v, max u v w}) :
    X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} := by
  let : EssentiallySmall.{max u v w} X.C := essentiallySmallSelf X.C
  let : SmallCategory (SmallModel.{max u v w} X.C) := smallCategorySmallModel X.C
  let K : GrothendieckTopology (SmallModel.{max u v w} X.C) :=
    (equivSmallModel.{max u v w} X.C).inverse.inducedTopology X.J
  have : K.WEqualsLocallyBijective AddCommGrpCat.{max u v w} := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v,
    max u v w, u, (max u v w)+1, max u v w, max u v w, max u v w} X.J

private theorem isIso_sheafify_of_cover_bijective
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    {M N : PresheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj}
    (φ : M ⟶ N)
    (h : ∀ U : X.C, ∃ (I : Type (max u v)) (V : I → X.C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ X.J U ∧
        ∀ i, Function.Bijective (φ.app (Opposite.op (V i)))) :
    IsIso ((DCAG.SheafOfModules.Tensor.sheafification X.O).map φ) := by
  let ψ := (PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj).map φ
  have hw : X.J.W ψ := by
    apply (X.J.W_iff_isLocallyBijective ψ).mpr
    constructor
    · constructor
      intro U x y hxy
      obtain ⟨I, V, f, hf, hi⟩ := h U.unop
      apply X.J.superset_covering _ hf
      apply (Sieve.generate_le_iff _ _).mpr
      rintro W g ⟨i⟩
      apply (hi i).injective
      change (φ.app (Opposite.op (V i))).hom (M.map (f i).op x) =
        (φ.app (Opposite.op (V i))).hom (M.map (f i).op y)
      exact (PresheafOfModules.naturality_apply φ (f i).op x).trans
        ((congrArg (N.map (f i).op) hxy).trans
          (PresheafOfModules.naturality_apply φ (f i).op y).symm)
    · constructor
      intro U x
      obtain ⟨I, V, f, hf, hi⟩ := h U
      apply X.J.superset_covering _ hf
      apply (Sieve.generate_le_iff _ _).mpr
      rintro W g ⟨i⟩
      exact (hi i).surjective _
  rw [DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff]
  change (MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification.{max u v w}
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)) φ
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms.{max u v w,
    max u v w, v, u} (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)]
  exact hw

/-- **Stacks Project, Tag 0B8Q**, the unconditional clause. On the ringed topos of a ringed
site, a sheaf of modules which is locally free of rank one is invertible. -/
@[stacks 0B8Q "locally free of rank one implies invertible"]
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hL : AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank X L 1) :
    DCAG.SheafOfModules.IsInvertible X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property L := by
  let D : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
    ⟨internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val,
      internalHom_isSheaf _ _ _
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).isSheaf⟩
  let φ := dualEvaluation X L
  have hφ : IsIso ((DCAG.SheafOfModules.Tensor.sheafification X.O).map φ) := by
    apply isIso_sheafify_of_cover_bijective X
    intro U
    obtain ⟨I, V, f, hf, hi⟩ := exists_cover_localUnit X L hL U
    exact ⟨I, V, f, hf, fun i => dualEvaluation_bijective X L (V i)
      (Classical.choice (hi i))⟩
  apply (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.O.obj) (hO := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property) L).mpr
  exact ⟨D, ⟨@asIso _ _ _ _ _ hφ ≪≫
    (DCAG.SheafOfModules.Tensor.sheafification X.O).mapIso
      ((DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso X.O).app
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).symm ≪≫
    (asIso (DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).counit).app
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))⟩⟩

end AlgebraicGeometry.RingedSite

end
