/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeApproximation.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/RelativeApproximationOfSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; merged and revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType

/-!
# Approximation of a morphism of algebraic spaces by morphisms of finite type over `ℤ`

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `Spec ℤ`, where `X = lim X_i` and
`Y = lim Y_j` are directed limits of quasi-separated algebraic spaces of finite type over `Spec ℤ`
with affine transition morphisms.  Then `f` is the limit of a system of morphisms `X_i ⟶ Y_j`.

## Main definitions

* `AlgebraicGeometry.Space.HasSmallNoetherianApproximation`: a space is such a limit, with an index
  set that is small for the site.
* `AlgebraicGeometry.Space.RelativeApproximation`: a morphism as the limit of such a system.

## Main results

* `AlgebraicGeometry.Space.hasRelativeApproximation_of_hasSmallNoetherianApproximation`

## Implementation notes

The system is indexed by the morphisms `X_i ⟶ Y_j` that are compatible with `f`, ordered by their
squares with the transition morphisms. Since a morphism from the limit `X` to a space `Y_j` of
finite presentation comes from a stage `X_i`, they form a directed set, and each `X_i` and each
`Y_j` is refined by one of them (Stacks 0CP4). A morphism of presheaves lives in `Type (u + 1)`, and
so does the index set.

## References

* [Stacks Project, Tag 0GS3](https://stacks.math.columbia.edu/tag/0GS3)
* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 0CP4](https://stacks.math.columbia.edu/tag/0CP4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### The spaces of finite type over `Spec ℤ` -/

section Terminal

variable (B : BigFppfSite.{u})

/-- The view over `Spec ℤ` of a presheaf on the site over `Spec ℤ` is that presheaf. -/
private noncomputable def viewOverIntegersTerminalIso
    (F : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) :
    viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F ≅ F :=
  have h : integersMap B (⊤_ Scheme.{u}) B.contains_terminal = 𝟙 (B.obj B.contains_terminal) :=
    ObjectProperty.hom_ext _ (terminal.hom_ext _ _)
  let e : OverShriek.relocalizeRestrict (𝟙 (B.obj B.contains_terminal)) ≅ 𝟭
    ((Over (B.obj B.contains_terminal))ᵒᵖ ⥤ Type u) :=
    (Functor.whiskeringLeft _ _ _).mapIso (NatIso.op (Over.mapId (B.obj B.contains_terminal))).symm
  eqToIso (congrArg (fun m ↦ (OverShriek.relocalizePresheafFunctor m).obj F) h) ≪≫
    (Adjunction.leftAdjointUniq (OverShriek.relocalizeAdjunction (𝟙 (B.obj B.contains_terminal)))
      (Adjunction.id.ofNatIsoRight e.symm)).app F

/-- The presheaf represented by `Spec ℤ` is terminal. -/
private noncomputable def yonedaTerminalIso :
    yoneda.obj (Over.mk (𝟙 (B.obj B.contains_terminal))) ≅ ⊤_
      ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) :=
  ((Over.mkIdTerminal (X := B.obj B.contains_terminal)).isTerminalObj yoneda _).uniqueUpToIso
    terminalIsTerminal

/-- The terminal presheaf is locally Noetherian, as `ℤ` is a Noetherian ring. -/
private theorem isLocallyNoetherian_terminalPresheaf :
    HasEtaleLocalProperty B (⊤_ Scheme.{u}) B.contains_terminal
      (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u))
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) := by
  have key (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.RespectsIso] :
      (P.inverseImage (BigFppfOver.toScheme B _ B.contains_terminal)).presheaf
      (yonedaTerminalIso B).hom :=
    presheaf_of_isIso B _ B.contains_terminal (MorphismProperty.RespectsIso.inverseImage _ _)
      (fun U ↦ by simpa using P.id_mem ((BigFppfOver.toScheme B _ B.contains_terminal).obj U)) _
  have : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact ⟨Over.mk (𝟙 (B.obj B.contains_terminal)), _, key @Surjective, key @Etale,
    isLocallyNoetherian_terminal⟩

variable {B} {F : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}

/-- An algebraic space of finite type over `Spec ℤ` is quasi-compact. -/
private theorem isQuasiCompactSpace_of_isFiniteTypeOverIntegers
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F))) :
    IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal F := by
  have hT : IsAffine (⊤_ Scheme.{u}) :=
    IsAffine.of_isIso (specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal).inv
  exact isQuasiCompactSpace_of_iso B _ B.contains_terminal (viewOverIntegersTerminalIso B F)
    (isQuasiCompactSpace_of_iso B _ B.contains_terminal (asIso (pullback.snd (𝟙 _) _))
      (h.2 _ (isAlgebraicSpace_terminal B _ B.contains_terminal)
        (isQuasiCompactSpace_of_iso B _ B.contains_terminal
        (yonedaTerminalIso B) (isQuasiCompactSpace_yoneda_of_isAffine B _ B.contains_terminal _ hT))
          (𝟙 _)))

/-- An algebraic space of finite type over `Spec ℤ` is locally of finite presentation over
`Spec ℤ`. -/
private theorem isLocallyOfFinitePresentation_of_isFiniteTypeOverIntegers
    (hF : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal F)
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F))) :
    IsLocallyOfFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from F) :=
  isLocallyOfFinitePresentation_of_isLocallyOfFiniteType B _ B.contains_terminal hF
    (isAlgebraicSpace_terminal B _ B.contains_terminal) (terminal.from F)
      (isLocallyNoetherian_terminalPresheaf B)
    ((isLocallyOfFiniteType_terminal_iff_of_iso B _ B.contains_terminal
      (viewOverIntegersTerminalIso B F)).mp h.1)

end Terminal

/-! ### Approximations -/

/-- The presheaf `X` is the limit of a directed system of quasi-separated algebraic spaces of finite
type over `Spec ℤ` with affine transition morphisms, whose index set is small for the site. -/
abbrev HasSmallNoetherianApproximation (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ A : NoetherianApproximation B S hS X, #A.I < B.cutoff.ord.cof

/-- An approximation of a morphism `f : X ⟶ Y` over `Spec ℤ`: a directed system of morphisms of
quasi-separated algebraic spaces of finite type over `Spec ℤ`, with affine transition morphisms on
both sides, whose limit is `f`. -/
structure RelativeApproximation (B : BigFppfSite.{u})
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) where
  /-- The directed set indexing the system. -/
  I : Type (u + 1)
  /-- Its order. -/
  [preorder : Preorder I]
  /-- A directed set is nonempty. -/
  [nonempty : Nonempty I]
  /-- A directed set is directed. -/
  [isDirected : IsDirected I (· ≤ ·)]
  /-- The inverse system of morphisms, a functor into the arrow category out of the opposite of
  the index set. -/
  diagram : Iᵒᵖ ⥤ Arrow ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
  /-- The source of every stage is an algebraic space over `Spec ℤ`. -/
  isAlgebraicSpace_left (j : Iᵒᵖ) :
    IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (diagram.obj j).left
  /-- The target of every stage is an algebraic space over `Spec ℤ`. -/
  isAlgebraicSpace_right (j : Iᵒᵖ) :
    IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (diagram.obj j).right
  /-- The transition morphisms of the sources are affine. -/
  isAffineHom_left {j j' : Iᵒᵖ} (g : j ⟶ j') :
    IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (diagram.map g).left
  /-- The transition morphisms of the targets are affine. -/
  isAffineHom_right {j j' : Iᵒᵖ} (g : j ⟶ j') :
    IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (diagram.map g).right
  /-- The source of every stage is quasi-separated. -/
  isAbsolutelyQuasiSeparated_left (j : Iᵒᵖ) :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (diagram.obj j).left
  /-- The target of every stage is quasi-separated. -/
  isAbsolutelyQuasiSeparated_right (j : Iᵒᵖ) :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (diagram.obj j).right
  /-- The source of every stage is of finite type over `Spec ℤ`. -/
  isFiniteTypeOverIntegers_left (j : Iᵒᵖ) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from
      (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal (diagram.obj j).left))
  /-- The target of every stage is of finite type over `Spec ℤ`. -/
  isFiniteTypeOverIntegers_right (j : Iᵒᵖ) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from
      (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal (diagram.obj j).right))
  /-- The projections from `f` to the stages, a cone in the arrow category. -/
  π : (Functor.const Iᵒᵖ).obj (Arrow.mk f) ⟶ diagram
  /-- They exhibit `f` as the limit of the system. -/
  isLimit : IsLimit (Cone.mk (Arrow.mk f) π)

/-- The morphism `f` has a relative approximation. -/
abbrev HasRelativeApproximation (B : BigFppfSite.{u})
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  Nonempty (RelativeApproximation B f)

/-! ### The system of a morphism -/

attribute [local instance] NoetherianApproximation.preorder NoetherianApproximation.nonempty
  NoetherianApproximation.isDirected

section System

variable {B : BigFppfSite.{u}}
  {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
  (P : NoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal X)
  (Q : NoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal Y)

/-- Let `X = lim P_i` and `Y = lim Q_j`.  A morphism `P_i ⟶ Q_j` that is compatible with
`f : X ⟶ Y`. -/
private structure CompatibleHom where
  /-- The index `i`. -/
  source : P.I
  /-- The index `j`. -/
  target : Q.I
  /-- The morphism `P_i ⟶ Q_j`. -/
  hom : P.diagram.obj (op source) ⟶ Q.diagram.obj (op target)
  /-- The square with `f` commutes. -/
  w : P.π.app (op source) ≫ hom = f ≫ Q.π.app (op target)

variable {f P Q}

namespace CompatibleHom

/-- A morphism `P_i' ⟶ Q_j'` is above `P_i ⟶ Q_j` if `i ≤ i'`, `j ≤ j'` and the square of the
transition morphisms commutes. -/
private instance : Preorder (CompatibleHom f P Q) where
  le a b := ∃ (h : a.source ≤ b.source) (h' : a.target ≤ b.target),
    P.diagram.map (homOfLE h).op ≫ a.hom = b.hom ≫ Q.diagram.map (homOfLE h').op
  le_refl a := ⟨le_rfl, le_rfl, by simp⟩
  le_trans a b c := fun ⟨h₁, h₁', h⟩ ⟨h₂, h₂', h'⟩ ↦ ⟨h₁.trans h₂, h₁'.trans h₂', by
    rw [← homOfLE_comp h₁ h₂, ← homOfLE_comp h₁' h₂', op_comp, op_comp, Functor.map_comp,
      Functor.map_comp, Category.assoc, h, reassoc_of% h']⟩

private theorem monotone_source : Monotone (source (f := f) (P := P) (Q := Q)) :=
  fun _ _ ⟨h, _⟩ ↦ h

private theorem monotone_target : Monotone (target (f := f) (P := P) (Q := Q)) :=
  fun _ _ ⟨_, h, _⟩ ↦ h

/-- The composite of a compatible morphism with a transition morphism `P_i ⟶ P_a`. -/
private noncomputable def restrict (a : CompatibleHom f P Q) {i : P.I} (h : a.source ≤ i) :
    CompatibleHom f P Q where
  source := i
  target := a.target
  hom := P.diagram.map (homOfLE h).op ≫ a.hom
  w := by rw [← a.w, ← Category.assoc, (Cone.mk X P.π).w]

private theorem le_restrict (a : CompatibleHom f P Q) {i : P.I} (h : a.source ≤ i) :
    a ≤ a.restrict h :=
  ⟨h, le_rfl, by simp [restrict]⟩

/-- Over each `Q_j` there is a compatible morphism `P_i ⟶ Q_j`. -/
private theorem exists_target_eq
    (hP : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal P.diagram)
    (j : Q.I) : ∃ a : CompatibleHom f P Q, a.target = j := by
  obtain ⟨k, -, t, ht, -⟩ := exists_stage_map_of_siteContainsBaseChangeLimits P.isLimit hP
    P.isAlgebraicSpace (fun i ↦ isQuasiCompactSpace_of_isFiniteTypeOverIntegers
      (P.isFiniteTypeOverIntegers i)) P.isAffineHom_map
    (Q.isAlgebraicSpace (op j)) (isAlgebraicSpace_terminal B _ B.contains_terminal)
      (terminal.from _)
    (isLocallyOfFinitePresentation_of_isFiniteTypeOverIntegers (Q.isAlgebraicSpace (op j))
      (Q.isFiniteTypeOverIntegers (op j))) P.isAbsolutelyQuasiSeparated (f ≫ Q.π.app (op j))
    (i := op (Classical.arbitrary P.I)) (terminal.from _) (terminal.hom_ext _ _)
  exact ⟨⟨k.unop, j, t, ht⟩, rfl⟩

/-- If the target of `c` is above that of `a`, then some restriction of `c` is above `a`. -/
private theorem exists_le_restrict
    (hP : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal P.diagram)
    (a c : CompatibleHom f P Q)
    (h : a.target ≤ c.target) : ∃ (i : P.I) (hi : c.source ≤ i), a ≤ c.restrict hi := by
  obtain ⟨i, hai, hci⟩ := exists_ge_ge a.source c.source
  have heq : P.π.app (op i) ≫ P.diagram.map (homOfLE hai).op ≫ a.hom =
      P.π.app (op i) ≫ P.diagram.map (homOfLE hci).op ≫ c.hom ≫ Q.diagram.map (homOfLE h).op := by
    have hQ : Q.π.app (op c.target) ≫ Q.diagram.map (homOfLE h).op = Q.π.app (op a.target) :=
      (Cone.mk Y Q.π).w (homOfLE h).op
    have h₁ : _ = f ≫ Q.π.app (op a.target) := (a.restrict hai).w
    have h₂ : _ = f ≫ Q.π.app (op c.target) := (c.restrict hci).w
    refine h₁.trans ?_
    rw [← hQ, ← Category.assoc f, ← h₂]
    simp [restrict]
  obtain ⟨k, m, hk⟩ := exists_stage_eq_of_siteContainsBaseChangeLimits P.isLimit hP
    P.isAlgebraicSpace (fun i ↦ isQuasiCompactSpace_of_isFiniteTypeOverIntegers
      (P.isFiniteTypeOverIntegers i)) P.isAffineHom_map
    (Q.isAlgebraicSpace (op a.target)) (isAlgebraicSpace_terminal B _ B.contains_terminal)
      (terminal.from _)
    (isLocallyOfFinitePresentation_of_isFiniteTypeOverIntegers (Q.isAlgebraicSpace _)
      (Q.isFiniteTypeOverIntegers _)) (i := op i) (P.diagram.map (homOfLE hai).op ≫ a.hom)
    (P.diagram.map (homOfLE hci).op ≫ c.hom ≫ Q.diagram.map (homOfLE h).op)
    (terminal.hom_ext _ _) heq
  refine ⟨k.unop, hci.trans (leOfHom m.unop), hai.trans (leOfHom m.unop), h, ?_⟩
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc] at hk
  exact hk.trans (Category.assoc _ _ _).symm

private theorem isDirected
    (hP : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal P.diagram) :
    IsDirected (CompatibleHom f P Q) (· ≤ ·) where
  directed a b := by
    obtain ⟨j, hj, hj'⟩ := exists_ge_ge a.target b.target
    obtain ⟨c, rfl⟩ := exists_target_eq (f := f) hP j
    obtain ⟨i, hi, h⟩ := exists_le_restrict hP a c hj
    obtain ⟨i', hi', h'⟩ := exists_le_restrict hP b (c.restrict hi) hj'
    exact ⟨_, h.trans (le_restrict _ hi'), h'⟩

variable (f P Q) in
/-- The system of the compatible morphisms. -/
private noncomputable def diagram :
    (CompatibleHom f P Q)ᵒᵖ ⥤ Arrow
      ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) where
  obj a := Arrow.mk a.unop.hom
  map h := Arrow.homMk (P.diagram.map (monotone_source.functor.op.map h))
    (Q.diagram.map (monotone_target.functor.op.map h)) (leOfHom h.unop).choose_spec.choose_spec
  map_id _ := Arrow.hom_ext _ _
    ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (P.diagram.map_id _))
    ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Q.diagram.map_id _))
  map_comp _ _ := Arrow.hom_ext _ _
    ((congrArg _ (CategoryTheory.Functor.map_comp _ _ _)).trans (P.diagram.map_comp _ _))
    ((congrArg _ (CategoryTheory.Functor.map_comp _ _ _)).trans (Q.diagram.map_comp _ _))

/-- The projection of the system to the index set of `P` is final. -/
private theorem final_source
    (hP : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal P.diagram) :
    (monotone_source (f := f) (P := P) (Q := Q)).functor.Final := by
  have := isDirected (f := f) (Q := Q) hP
  refine monotone_source.final_functor_iff.2 fun i ↦ ?_
  obtain ⟨a, -⟩ := exists_target_eq (f := f) hP (Classical.arbitrary Q.I)
  obtain ⟨k, hk, hk'⟩ := exists_ge_ge a.source i
  exact ⟨a.restrict hk, hk'⟩

/-- The projection of the system to the index set of `Q` is final. -/
private theorem final_target
    (hP : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal P.diagram) :
    (monotone_target (f := f) (P := P) (Q := Q)).functor.Final := by
  have := isDirected (f := f) (Q := Q) hP
  refine monotone_target.final_functor_iff.2 fun j ↦ ?_
  obtain ⟨a, ha⟩ := exists_target_eq (f := f) hP j
  exact ⟨a, ha.ge⟩

variable (f P Q) in
/-- The morphism `f` as a cone over the system. -/
private noncomputable def cone : Cone (diagram f P Q) where
  pt := Arrow.mk f
  π :=
    { app a := Arrow.homMk (P.π.app (op a.unop.source)) (Q.π.app (op a.unop.target)) a.unop.w
      naturality _ _ h := Arrow.hom_ext _ _ (P.π.naturality (monotone_source.functor.op.map h))
        (Q.π.naturality (monotone_target.functor.op.map h)) }

/-- The morphism `f` is the limit of the system. -/
private noncomputable def isLimitCone
    (hP : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal P.diagram) :
      IsLimit (cone f P Q) :=
  have := final_source (f := f) (Q := Q) hP
  have := final_target (f := f) (Q := Q) hP
  Comma.fstSndJointlyReflectLimit
    ((Functor.Initial.isLimitWhiskerEquiv monotone_source.functor.op _).symm P.isLimit)
    ((Functor.Initial.isLimitWhiskerEquiv monotone_target.functor.op _).symm Q.isLimit)

end CompatibleHom

end System

/-- Let `X` and `Y` be limits of directed systems, small for the site, of quasi-separated algebraic
spaces of finite type over `Spec ℤ` with affine transition morphisms.  Then a morphism `f : X ⟶ Y`
is the limit of a directed system of morphisms of such spaces. -/
theorem hasRelativeApproximation_of_hasSmallNoetherianApproximation (B : BigFppfSite.{u})
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (hX : HasSmallNoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hY : HasSmallNoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal Y) :
    HasRelativeApproximation B f := by
  obtain ⟨P, hPI⟩ := hX
  obtain ⟨Q, -⟩ := hY
  have hP := IsSiteSmall.siteContainsBaseChangeLimits B _ B.contains_terminal P.diagram
    (.of_lt_cof_op hPI)
  obtain ⟨a, -⟩ := CompatibleHom.exists_target_eq (f := f) (Q := Q) hP (Classical.arbitrary Q.I)
  exact ⟨{
    I := CompatibleHom f P Q
    nonempty := ⟨a⟩
    isDirected := CompatibleHom.isDirected hP
    diagram := CompatibleHom.diagram f P Q
    isAlgebraicSpace_left _ := P.isAlgebraicSpace _
    isAlgebraicSpace_right _ := Q.isAlgebraicSpace _
    isAffineHom_left _ := P.isAffineHom_map _
    isAffineHom_right _ := Q.isAffineHom_map _
    isAbsolutelyQuasiSeparated_left _ := P.isAbsolutelyQuasiSeparated _
    isAbsolutelyQuasiSeparated_right _ := Q.isAbsolutelyQuasiSeparated _
    isFiniteTypeOverIntegers_left _ := P.isFiniteTypeOverIntegers _
    isFiniteTypeOverIntegers_right _ := Q.isFiniteTypeOverIntegers _
    π := (CompatibleHom.cone f P Q).π
    isLimit := CompatibleHom.isLimitCone hP }⟩

end AlgebraicGeometry.Space
