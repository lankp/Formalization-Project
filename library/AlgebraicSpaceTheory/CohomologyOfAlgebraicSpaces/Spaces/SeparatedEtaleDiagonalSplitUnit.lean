/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedEtaleDiagonalSplitUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalChartFunctoriality
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Extension by zero across the diagonal of a separated étale morphism

Let `f : X ⟶ Y` be a separated étale morphism of algebraic spaces, with diagonal `Δ`. An étale chart
`V` of `X ×_Y X` is the disjoint union of `V ×_{X ×_Y X} X` and its complement. Extension by zero is
a morphism `Δ_*Δ^*ℳ ⟶ ℳ` of modules on `X ×_Y X`.

## References

* [Stacks Project, Tag 0HAP](https://stacks.math.columbia.edu/tag/0HAP)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
  (hsep : IsSeparated B S hS f.hom)
  (M : Modules.{u, u} B S hS (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2)

/-- A section of `M` over `V ×_{X ×_Y X} X` and one over its complement glue to a unique section
over `V`. -/
theorem existsUnique_glue_diagonalChartPair
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (s : M.val.obj (op (diagonalChart B S hS f het hsep V)))
    (t : M.val.obj (op (diagonalChartComplement B S hS f het hsep V))) :
    ∃! x : M.val.obj (op V),
      M.val.map (diagonalChartHom B S hS f het hsep V).op x = s ∧
        M.val.map (diagonalChartComplementHom B S hS f het hsep V).op x = t :=
  existsUnique_section_of_diagonalChartPair B S hS f het hsep
    (DCAG.SheafOfModules.isSheaf_forgetPresheaf M) V s t

/-- The section of `M` over `V` that is a given one on `V ×_{X ×_Y X} X` and zero on the complement.
-/
noncomputable def diagonalExtendByZero (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (s : M.val.obj (op (diagonalChart B S hS f het hsep V))) : M.val.obj (op V) :=
  (existsUnique_glue_diagonalChartPair B S hS f het hsep M V s 0).choose

/-- The extension of `s` by zero restricts to `s` on `V ×_{X ×_Y X} X`. -/
theorem diagonalExtendByZero_res (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (s : M.val.obj (op (diagonalChart B S hS f het hsep V))) :
    M.val.map (diagonalChartHom B S hS f het hsep V).op
        (diagonalExtendByZero B S hS f het hsep M V s) = s :=
  (existsUnique_glue_diagonalChartPair B S hS f het hsep M V s 0).choose_spec.1.1

/-- The extension by zero restricts to zero on the complement of `V ×_{X ×_Y X} X`. -/
theorem diagonalExtendByZero_res_complement
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (s : M.val.obj (op (diagonalChart B S hS f het hsep V))) :
    M.val.map (diagonalChartComplementHom B S hS f het hsep V).op
        (diagonalExtendByZero B S hS f het hsep M V s) = 0 :=
  (existsUnique_glue_diagonalChartPair B S hS f het hsep M V s 0).choose_spec.1.2

/-- A section with the two restrictions of the extension of `s` by zero is equal to it. -/
theorem eq_diagonalExtendByZero (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (s : M.val.obj (op (diagonalChart B S hS f het hsep V))) (x : M.val.obj (op V))
    (h₁ : M.val.map (diagonalChartHom B S hS f het hsep V).op x = s)
    (h₂ : M.val.map (diagonalChartComplementHom B S hS f het hsep V).op x = 0) :
    x = diagonalExtendByZero B S hS f het hsep M V s :=
  (existsUnique_glue_diagonalChartPair B S hS f het hsep M V s 0).choose_spec.2 x ⟨h₁, h₂⟩

/-- Extension by zero is additive. -/
theorem diagonalExtendByZero_add (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (s s' : M.val.obj (op (diagonalChart B S hS f het hsep V))) :
    diagonalExtendByZero B S hS f het hsep M V (s + s') =
      diagonalExtendByZero B S hS f het hsep M V s +
        diagonalExtendByZero B S hS f het hsep M V s' := by
  refine (eq_diagonalExtendByZero B S hS f het hsep M V (s + s') _ ?_ ?_).symm
  · refine Eq.trans (map_add _ _ _) ?_
    exact congrArg₂ (· + ·) (diagonalExtendByZero_res B S hS f het hsep M V s)
      (diagonalExtendByZero_res B S hS f het hsep M V s')
  · refine Eq.trans (map_add _ _ _) ?_
    rw [diagonalExtendByZero_res_complement, diagonalExtendByZero_res_complement, add_zero]

/-- The extension by zero of `r' • s` is `r` times that of `s`, if `r` restricts to `r'`. -/
theorem diagonalExtendByZero_smul (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
      (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2).O)).obj.obj (op V))
    (r' : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
      (selfFibreSquare B S hS f).1
      (selfFibreSquare B S hS f).2).O)).obj.obj (op (diagonalChart B S hS f het hsep V)))
    (hr : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
      (selfFibreSquare B S hS f).1
      (selfFibreSquare B S hS f).2).O)).obj.map (diagonalChartHom B S hS f het hsep V).op r = r')
    (s : M.val.obj (op (diagonalChart B S hS f het hsep V))) :
    diagonalExtendByZero B S hS f het hsep M V (r' • s) =
      r • diagonalExtendByZero B S hS f het hsep M V s := by
  subst hr
  refine (eq_diagonalExtendByZero B S hS f het hsep M V _ _ ?_ ?_).symm
  · refine Eq.trans (PresheafOfModules.map_smul M.val _ r _) ?_
    congr 1
    exact diagonalExtendByZero_res B S hS f het hsep M V s
  · refine Eq.trans (PresheafOfModules.map_smul M.val _ r _) ?_
    exact Eq.trans (congrArg _ (diagonalExtendByZero_res_complement B S hS f het hsep M V s))
      (smul_zero _)

/-- A commutative square of charts gives a commutative square of restrictions. -/
private theorem map_map_eq_of_comp_eq {P Q W V : SmallEtale B S hS (selfFibreSquare B S hS f).1}
    (a : P ⟶ Q) (b : Q ⟶ V) (c : P ⟶ W) (j : W ⟶ V) (h : a ≫ b = c ≫ j)
    (x : M.val.obj (op V)) :
    M.val.map c.op (M.val.map j.op x) = M.val.map a.op (M.val.map b.op x) :=
  (M.val.map_comp_apply j.op c.op x).symm.trans
    ((M.val.congr_map_apply (congrArg Quiver.Hom.op h.symm) x).trans
      (M.val.map_comp_apply b.op a.op x))

/-- Extension by zero commutes with the restriction to a chart over `V`. -/
theorem diagonalExtendByZero_naturality
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (j : W ⟶ V)
    (s : M.val.obj (op (diagonalChart B S hS f het hsep V))) :
    M.val.map j.op (diagonalExtendByZero B S hS f het hsep M V s) =
      diagonalExtendByZero B S hS f het hsep M W
        (M.val.map (diagonalChartMap B S hS f het hsep j).op s) := by
  refine eq_diagonalExtendByZero B S hS f het hsep M W _ _ ?_ ?_
  · refine (map_map_eq_of_comp_eq B S hS f M _ _ _ j
      (diagonalChartMap_comp_diagonalChartHom B S hS f het hsep j) _).trans ?_
    exact congrArg _ (diagonalExtendByZero_res B S hS f het hsep M V s)
  · refine (map_map_eq_of_comp_eq B S hS f M _ _ _ j
      (diagonalChartComplementMap_comp_diagonalChartComplementHom B S hS f het hsep j) _).trans ?_
    exact Eq.trans
      (congrArg _ (diagonalExtendByZero_res_complement B S hS f het hsep M V s))
      (map_zero _)

/-- The homomorphism of rings of the base change of charts along `Δ` is the restriction of functions
along `V ×_{X ×_Y X} X ⟶ V`. -/
theorem smallBaseChangeSharp_app_diagonalChartHom
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    (smallBaseChangeSharp B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).hom.app (op V) =
      (smallEtaleRingSheaf B S hS (selfFibreSquare B S hS f).1
        (selfFibreSquare B S hS f).2).obj.map
        (diagonalChartHom B S hS f het hsep V).op :=
  ((NatTrans.congr_app (smallBaseChangeSharp_counit B S hS (selfFibreDiagonal B S hS f)
    (isEtale_selfFibreDiagonal B S hS f het)
    (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)) (op V)).trans
      (Category.comp_id _)).symm

/-- The module `Δ^*ℳ` on `X`. -/
noncomputable abbrev diagonalRestrict :=
  (etaleModulePullback.{u, u} B S hS (selfFibreDiagonal B S hS f)
    (isEtale_selfFibreDiagonal B S hS f het)).obj M

/-- The module `Δ_*Δ^*ℳ` on `X ×_Y X`. -/
noncomputable def diagonalPushforwardRestrict : Modules.{u, u} B S hS (selfFibreSquare B S hS f).1
    (selfFibreSquare B S hS f).2 :=
  (smallBaseChangeModulePushforward.{u, u} B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).obj
    (diagonalRestrict B S hS f het M)

/-- Extension by zero on the sections of `Δ^*ℳ` over the base change of the chart `V`. -/
noncomputable def extendByZeroRestrictFun (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    (diagonalRestrict B S hS f het M).val.obj
      (op ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).obj V)) →
      M.val.obj (op V) :=
  fun s ↦ diagonalExtendByZero B S hS f het hsep M V s

/-- Extension by zero on the sections of `Δ_*Δ^*ℳ` over the chart `V`. -/
noncomputable def extendByZeroFun (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    (diagonalPushforwardRestrict B S hS f het hsep M).val.obj (op V) → M.val.obj (op V) :=
  extendByZeroRestrictFun B S hS f het hsep M V

/-- Extension by zero is additive on the sections of `Δ^*ℳ`. -/
theorem extendByZeroRestrictFun_add (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (x y : (diagonalRestrict B S hS f het M).val.obj
      (op ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).obj V))) :
    extendByZeroRestrictFun B S hS f het hsep M V (x + y) =
      extendByZeroRestrictFun B S hS f het hsep M V x +
        extendByZeroRestrictFun B S hS f het hsep M V y :=
  diagonalExtendByZero_add B S hS f het hsep M V x y

/-- Extension by zero is additive on the sections of `Δ_*Δ^*ℳ`. -/
theorem extendByZeroFun_add (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (x y : (diagonalPushforwardRestrict B S hS f het hsep M).val.obj (op V)) :
    extendByZeroFun B S hS f het hsep M V (x + y) =
      extendByZeroFun B S hS f het hsep M V x + extendByZeroFun B S hS f het hsep M V y :=
  extendByZeroRestrictFun_add B S hS f het hsep M V x y

/-- Extension by zero of `r₁ • x` is `r` times that of `x`, if `r` restricts to `r₁`. -/
theorem extendByZeroRestrictFun_smul (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
      (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2).O)).obj.obj (op V))
    (r₁ : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj
      (op ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
        (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).obj V)))
    (hr : (smallBaseChangeSharp B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).hom.app (op V) r = r₁)
    (x : (diagonalRestrict B S hS f het M).val.obj
      (op ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).obj V))) :
    extendByZeroRestrictFun B S hS f het hsep M V (r₁ • x) =
      r • extendByZeroRestrictFun B S hS f het hsep M V x :=
  diagonalExtendByZero_smul B S hS f het hsep M V r r₁
    (((ConcreteCategory.congr_hom
      (smallBaseChangeSharp_app_diagonalChartHom B S hS f het hsep V) r).symm).trans hr) x

/-- Extension by zero is linear on the sections of `Δ_*Δ^*ℳ`. -/
theorem extendByZeroFun_smul (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
      (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2).O)).obj.obj (op V))
    (x : (diagonalPushforwardRestrict B S hS f het hsep M).val.obj (op V)) :
    extendByZeroFun B S hS f het hsep M V (r • x) =
      r • extendByZeroFun B S hS f het hsep M V x :=
  extendByZeroRestrictFun_smul B S hS f het hsep M V r _ rfl x

/-- Extension by zero on the sections of `Δ^*ℳ` is natural in the chart. -/
theorem extendByZeroRestrictFun_naturality
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (j : W ⟶ V)
    (x : (diagonalRestrict B S hS f het M).val.obj
      (op ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).obj V))) :
    extendByZeroRestrictFun B S hS f het hsep M W
        ((diagonalRestrict B S hS f het M).val.map
          ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
          (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).map j).op x) =
      M.val.map j.op (extendByZeroRestrictFun B S hS f het hsep M V x) :=
  (diagonalExtendByZero_naturality B S hS f het hsep M j x).symm

/-- Extension by zero on the sections of `Δ_*Δ^*ℳ` is natural in the chart. -/
theorem extendByZeroFun_naturality
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (j : W ⟶ V)
    (x : (diagonalPushforwardRestrict B S hS f het hsep M).val.obj (op V)) :
    extendByZeroFun B S hS f het hsep M W
        ((diagonalPushforwardRestrict B S hS f het hsep M).val.map j.op x) =
      M.val.map j.op (extendByZeroFun B S hS f het hsep M V x) :=
  extendByZeroRestrictFun_naturality B S hS f het hsep M j x

/-- Extension by zero over the chart `V` as an `𝒪(V)`-linear map. -/
noncomputable def extendByZeroLinear (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    (diagonalPushforwardRestrict B S hS f het hsep M).val.obj (op V) →ₗ[
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2).O)).obj.obj (op V)]
      M.val.obj (op V) where
  toFun := extendByZeroFun B S hS f het hsep M V
  map_add' := extendByZeroFun_add B S hS f het hsep M V
  map_smul' := extendByZeroFun_smul B S hS f het hsep M V

/-- Extension by zero as a morphism `Δ_*Δ^*ℳ ⟶ ℳ` of presheaves of modules. -/
noncomputable def diagonalExtendByZeroHomVal :
    (diagonalPushforwardRestrict B S hS f het hsep M).val ⟶ M.val where
  app V :=
    letI : Module ((smallEtaleRingSheaf B S hS (selfFibreSquare B S hS f).1
        (selfFibreSquare B S hS f).2).obj.obj V)
        ((diagonalPushforwardRestrict B S hS f het hsep M).val.obj V) :=
      ((diagonalPushforwardRestrict B S hS f het hsep M).val.obj V).isModule
    letI : Module ((smallEtaleRingSheaf B S hS (selfFibreSquare B S hS f).1
        (selfFibreSquare B S hS f).2).obj.obj V) (M.val.obj V) :=
      (M.val.obj V).isModule
    ModuleCat.ofHom (X := (diagonalPushforwardRestrict B S hS f het hsep M).val.obj V)
      (Y := M.val.obj V)
      (extendByZeroLinear B S hS f het hsep M V.unop)
  naturality {_V _W} k :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      extendByZeroFun_naturality B S hS f het hsep M k.unop x)

/-- Extension by zero as a morphism `Δ_*Δ^*ℳ ⟶ ℳ` of modules on `X ×_Y X`. -/
noncomputable def diagonalExtendByZeroHom : (diagonalPushforwardRestrict B S hS f het hsep M) ⟶ M :=
  { val := diagonalExtendByZeroHomVal B S hS f het hsep M }

end AlgebraicGeometry.Space
