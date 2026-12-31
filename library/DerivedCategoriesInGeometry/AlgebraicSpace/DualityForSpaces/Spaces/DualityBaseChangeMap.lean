/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityBaseChangeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangePasting

/-!
# The base change map between right adjoints of the derived direct image

Let a cartesian square of quasi-compact quasi-separated algebraic spaces have `X` and `Y'` Tor
independent over `Y`, and let `a`, `a'` be the right adjoints of `Rf_*`, `Rf'_*` on `D_QCoh`.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap`: the base change map
  `L(g')^* ∘ a ⟶ a' ∘ Lg^*`.

## Main results

* `AlgebraicGeometry.Space.isIso_quasicoherentDerivedRightAdjointBaseChange`: the map
  `Rg'_* ∘ a' ⟶ a ∘ Rg_*` is an isomorphism.
* `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap_trace`: the base change map
  is compatible with the traces.
* `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap_vertical`,
  `quasicoherentDerivedRightAdjointBaseChangeMap_horizontal`: the base change map of two stacked
  squares.

## References

* [Stacks Project, Tag 0E5C](https://stacks.math.columbia.edu/tag/0E5C)
* [Stacks Project, Tag 0E5D](https://stacks.math.columbia.edu/tag/0E5D)
* [Stacks Project, Tag 0E5E](https://stacks.math.columbia.edu/tag/0E5E)
* [Stacks Project, Tag 0E5F](https://stacks.math.columbia.edu/tag/0E5F)
* [Stacks Project, Tag 0E5L](https://stacks.math.columbia.edu/tag/0E5L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS Y'.1)
  (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)

/-- The adjunction `Rf_* ⊣ a` of the square. -/
abbrev squareAdjF := quasicoherentDerivedRightAdjointAdjunction f hXqc hXqs hYqs
  (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
  (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)

/-- The adjunction `Rf'_* ⊣ a'` of the square. -/
abbrev squareAdjF' := quasicoherentDerivedRightAdjointAdjunction f'
  (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc)
  (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) hY'qs
  (isQuasiCompact_of_isQuasiCompactSpace B S hS Y'.2 hY'qs
    (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) f'.hom)
  (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
    (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) f'.hom)

/-- The adjunction `Lg^* ⊣ Rg_*` of the square. -/
abbrev squareAdjG := quasicoherentDerivedModuleAdjunction B S hS g
  (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hY'qc g.hom)
  (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y'.2 hY'qs g.hom)

/-- The adjunction `L(g')^* ⊣ Rg'_*` of the square. -/
abbrev squareAdjG' := quasicoherentDerivedModuleAdjunction B S hS g'
  (isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs
    (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) g'.hom)
  (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
    (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) g'.hom)

/-- The base change map `Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` on `D_QCoh` of the square. -/
abbrev squareBaseChange := quasicoherentDerivedBaseChange f g f' g' sq.w
  (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
  (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)
  (isQuasiCompact_of_isQuasiCompactSpace B S hS Y'.2 hY'qs
    (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) f'.hom)
  (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
    (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) f'.hom)

include hTor in
/-- The base change map on `D_QCoh` of a Tor independent cartesian square is an isomorphism. -/
theorem isIso_squareBaseChange :
    IsIso (squareBaseChange sq hXqc hXqs hYqs hY'qc hY'qs) :=
  isIso_quasicoherentDerivedBaseChange f g f' g' sq.w _ _ _ _
    (fun K => isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)
      hTor K.obj K.property)

include hTor in
/-- Let a cartesian square of quasi-compact quasi-separated algebraic spaces have `X` and `Y'` Tor
independent over `Y`. Then the map `Rg'_* ∘ a' ⟶ a ∘ Rg_*` is an isomorphism. -/
@[stacks 0E5C]
theorem isIso_quasicoherentDerivedRightAdjointBaseChange :
    IsIso (quasicoherentDerivedRightAdjointBaseChange sq hXqc hXqs hYqs hY'qc hY'qs) := by
  have := isIso_squareBaseChange sq hXqc hXqs hYqs hY'qc hY'qs hTor
  unfold quasicoherentDerivedRightAdjointBaseChange
  infer_instance

include hTor in
/-- The base change map `L(g')^* ∘ a ⟶ a' ∘ Lg^*` of a Tor independent cartesian square of
quasi-compact quasi-separated algebraic spaces. It is the unit of `Lg^* ⊣ Rg_*`, followed by the
inverse of `Rg'_* ∘ a' ⟶ a ∘ Rg_*` and the counit of `L(g')^* ⊣ Rg'_*`. -/
@[stacks 0E5D]
def quasicoherentDerivedRightAdjointBaseChangeMap :
    quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs ⋙ quasicoherentDerivedModulePullback g' ⟶
      quasicoherentDerivedModulePullback g ⋙
        quasicoherentDerivedRightAdjoint f'
          (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc)
          (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) hY'qs :=
  letI : IsIso (RightAdjointBaseChange.rightAdjointMate
      (squareAdjF hXqc hXqs hYqs) (squareAdjF' sq hXqc hXqs hYqs hY'qc hY'qs)
      (squareAdjG hYqs hY'qc hY'qs) (squareAdjG' sq hXqc hXqs hYqs hY'qc hY'qs)
      (squareBaseChange sq hXqc hXqs hYqs hY'qc hY'qs)) :=
    isIso_quasicoherentDerivedRightAdjointBaseChange sq hXqc hXqs hYqs hY'qc hY'qs hTor
  RightAdjointBaseChange.map
      (squareAdjF hXqc hXqs hYqs) (squareAdjF' sq hXqc hXqs hYqs hY'qc hY'qs)
      (squareAdjG hYqs hY'qc hY'qs) (squareAdjG' sq hXqc hXqs hYqs hY'qc hY'qs)
      (squareBaseChange sq hXqc hXqs hYqs hY'qc hY'qs)

/-- The mate of the base change map of a Tor independent square, for the adjunctions of the square,
is an isomorphism. -/
private theorem isIso_rightAdjointMate_squareBaseChange
    (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom) :
    IsIso (RightAdjointBaseChange.rightAdjointMate
      (squareAdjF hXqc hXqs hYqs) (squareAdjF' sq hXqc hXqs hYqs hY'qc hY'qs)
      (squareAdjG hYqs hY'qc hY'qs) (squareAdjG' sq hXqc hXqs hYqs hY'qc hY'qs)
      (squareBaseChange sq hXqc hXqs hYqs hY'qc hY'qs)) :=
  isIso_quasicoherentDerivedRightAdjointBaseChange sq hXqc hXqs hYqs hY'qc hY'qs hTor

include hTor in
/-- The trace maps and the base change maps agree. The pullback `Lg^*` of the trace `Rf_* a K ⟶ K`
is the base change map at `a K`, followed by `Rf'_*` of `L(g')^* a K ⟶ a' (Lg^* K)` and the trace
`Rf'_* a' (Lg^* K) ⟶ Lg^* K`. -/
@[stacks 0E5L]
theorem quasicoherentDerivedRightAdjointBaseChangeMap_trace (K) :
    (squareBaseChange sq hXqc hXqs hYqs hY'qc hY'qs).app
          ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K) ≫
        (quasicoherentDerivedPushforward B S hS f'
          (isQuasiCompact_of_isQuasiCompactSpace B S hS Y'.2 hY'qs
            (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) f'.hom)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
            (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) f'.hom)).map
          ((quasicoherentDerivedRightAdjointBaseChangeMap sq hXqc hXqs hYqs hY'qc hY'qs
            hTor).app K) ≫
        (squareAdjF' sq hXqc hXqs hYqs hY'qc hY'qs).counit.app
          ((quasicoherentDerivedModulePullback g).obj K) =
      (quasicoherentDerivedModulePullback g).map
        ((squareAdjF hXqc hXqs hYqs).counit.app K) :=
  let := isIso_rightAdjointMate_squareBaseChange sq hXqc hXqs hYqs hY'qc hY'qs hTor
  RightAdjointBaseChange.map_counit _ _ _ _ _ K

end Square

section Vertical

variable {X X' Y Y' Z Z' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
  {g' : Y' ⟶ Z'} {k : X' ⟶ X} {l : Y' ⟶ Y} {m : Z' ⟶ Z}
  (sqt : IsPullback k f' f l) (sqb : IsPullback l g' g m)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
  (hZqs : IsAbsolutelyQuasiSeparated B S hS Z.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS Y'.1)
  (hZ'qc : IsQuasiCompactSpace B S hS Z'.1) (hZ'qs : IsAbsolutelyQuasiSeparated B S hS Z'.1)
  (hTt : TorIndependent X.2 Y'.2 Y.2 f.hom l.hom)
  (hTb : TorIndependent Y.2 Z'.2 Z.2 g.hom m.hom)

include sqb hTt hTb in
/-- The outer rectangle of two vertically stacked Tor independent squares is Tor independent. -/
theorem torIndependent_rectangle_vertical :
    TorIndependent X.2 Z'.2 Z.2 (f ≫ g).hom m.hom :=
  torIndependent_comp_of_isPullback B S hS f g m l g'
    (AlgebraicSpaces.isPullback_hom B S hS sqb) hTb hTt

/-- Let two Tor independent cartesian squares of quasi-compact quasi-separated algebraic spaces be
stacked vertically. The base change map of the outer rectangle is the composite of those of the two
squares, up to the isomorphisms `a ∘ b ≅ c` and `a' ∘ b' ≅ c'` of right adjoints. -/
@[stacks 0E5E]
theorem quasicoherentDerivedRightAdjointBaseChangeMap_vertical (K) :
    (quasicoherentDerivedRightAdjointBaseChangeMap (sqt.paste_vert sqb) hXqc hXqs hZqs
        hZ'qc hZ'qs (torIndependent_rectangle_vertical sqb hTt hTb)).app K =
      (quasicoherentDerivedModulePullback k).map
          ((RightAdjointBaseChange.rightAdjointCompIso (squareAdjF hXqc hXqs hYqs)
            (squareAdjF hYqc hYqs hZqs) (squareAdjF hXqc hXqs hZqs)
            (quasicoherentDerivedPushforwardCompIso f g
              (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
              (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)
              (isQuasiCompact_of_isQuasiCompactSpace B S hS Z.2 hZqs hYqc g.hom)
              (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y.2 hYqs g.hom)
              (isQuasiCompact_of_isQuasiCompactSpace B S hS Z.2 hZqs hXqc (f ≫ g).hom)
              (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs
                (f ≫ g).hom))).inv.app K) ≫
        (quasicoherentDerivedRightAdjointBaseChangeMap sqt hXqc hXqs hYqs hY'qc hY'qs
          hTt).app ((quasicoherentDerivedRightAdjoint g hYqc hYqs hZqs).obj K) ≫
        (quasicoherentDerivedRightAdjoint f'
            (isQuasiCompactSpace_of_isPullback sqt hXqc hYqs hY'qc)
            (isAbsolutelyQuasiSeparated_of_isPullback sqt hXqs hY'qs) hY'qs).map
          ((quasicoherentDerivedRightAdjointBaseChangeMap sqb hYqc hYqs hZqs hZ'qc hZ'qs
            hTb).app K) ≫
        (RightAdjointBaseChange.rightAdjointCompIso (squareAdjF' sqt hXqc hXqs hYqs hY'qc hY'qs)
          (squareAdjF' sqb hYqc hYqs hZqs hZ'qc hZ'qs)
          (squareAdjF' (sqt.paste_vert sqb) hXqc hXqs hZqs hZ'qc hZ'qs)
          (quasicoherentDerivedPushforwardCompIso f' g'
            (isQuasiCompact_of_isQuasiCompactSpace B S hS Y'.2 hY'qs
              (isQuasiCompactSpace_of_isPullback sqt hXqc hYqs hY'qc) f'.hom)
            (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
              (isAbsolutelyQuasiSeparated_of_isPullback sqt hXqs hY'qs) f'.hom)
            (isQuasiCompact_of_isQuasiCompactSpace B S hS Z'.2 hZ'qs hY'qc g'.hom)
            (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y'.2 hY'qs g'.hom)
            (isQuasiCompact_of_isQuasiCompactSpace B S hS Z'.2 hZ'qs
              (isQuasiCompactSpace_of_isPullback sqt hXqc hYqs hY'qc) (f' ≫ g').hom)
            (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
              (isAbsolutelyQuasiSeparated_of_isPullback sqt hXqs hY'qs)
              (f' ≫ g').hom))).hom.app ((quasicoherentDerivedModulePullback m).obj K) := by
  have := isIso_squareBaseChange sqt hXqc hXqs hYqs hY'qc hY'qs hTt
  have := isIso_squareBaseChange sqb hYqc hYqs hZqs hZ'qc hZ'qs hTb
  have := isIso_squareBaseChange (sqt.paste_vert sqb) hXqc hXqs hZqs hZ'qc hZ'qs
    (torIndependent_rectangle_vertical sqb hTt hTb)
  exact RightAdjointBaseChange.map_app_vertical _ _ _ _ _ _
    (squareAdjG' sqt hXqc hXqs hYqs hY'qc hY'qs) (squareAdjG hYqs hY'qc hY'qs)
    (squareAdjG hZqs hZ'qc hZ'qs) _ _ _ _ _
    (quasicoherentDerivedBaseChange_vertical f g f' g' k l m sqt.w sqb.w _ _ _ _ _ _ _ _ _ _ _ _)
    K

end Vertical

section Horizontal

variable {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {f'' : X'' ⟶ Y''} {g : X' ⟶ X} {g' : X'' ⟶ X'} {h : Y' ⟶ Y} {h' : Y'' ⟶ Y'}
  (sqr : IsPullback g f' f h) (sql : IsPullback g' f'' f' h')
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
  (hX'qc : IsQuasiCompactSpace B S hS X'.1) (hX'qs : IsAbsolutelyQuasiSeparated B S hS X'.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS Y'.1)
  (hY''qc : IsQuasiCompactSpace B S hS Y''.1)
  (hY''qs : IsAbsolutelyQuasiSeparated B S hS Y''.1)
  (hTr : TorIndependent X.2 Y'.2 Y.2 f.hom h.hom)
  (hTl : TorIndependent X'.2 Y''.2 Y'.2 f'.hom h'.hom)

include sqr hTr hTl in
/-- The outer rectangle of two horizontally composed Tor independent squares is Tor independent. -/
theorem torIndependent_rectangle_horizontal :
    TorIndependent X.2 Y''.2 Y.2 f.hom (h' ≫ h).hom :=
  torIndependent_comp_right_of_isPullback B S hS f h h' g f'
    (AlgebraicSpaces.isPullback_hom B S hS sqr) hTr hTl

/-- Let two Tor independent cartesian squares of quasi-compact quasi-separated algebraic spaces be
composed horizontally. The base change map of the outer rectangle is the composite of those of the
two squares, up to the isomorphisms `L(g')^* ∘ Lg^* ≅ L(g ∘ g')^*` and `L(h')^* ∘ Lh^* ≅ L(h ∘
h')^*`. -/
@[stacks 0E5F]
theorem quasicoherentDerivedRightAdjointBaseChangeMap_horizontal (K) :
    (quasicoherentDerivedRightAdjointBaseChangeMap (sql.paste_horiz sqr) hXqc hXqs hYqs
        hY''qc hY''qs (torIndependent_rectangle_horizontal sqr hTr hTl)).app K =
      (quasicoherentDerivedModulePullbackCompIso g' g).inv.app
          ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K) ≫
        (quasicoherentDerivedModulePullback g').map
          ((quasicoherentDerivedRightAdjointBaseChangeMap sqr hXqc hXqs hYqs hY'qc hY'qs
            hTr).app K) ≫
        (quasicoherentDerivedRightAdjointBaseChangeMap sql hX'qc hX'qs hY'qs hY''qc
          hY''qs hTl).app ((quasicoherentDerivedModulePullback h).obj K) ≫
        (quasicoherentDerivedRightAdjoint f''
          (isQuasiCompactSpace_of_isPullback (sql.paste_horiz sqr) hXqc hYqs hY''qc)
          (isAbsolutelyQuasiSeparated_of_isPullback (sql.paste_horiz sqr) hXqs hY''qs)
          hY''qs).map ((quasicoherentDerivedModulePullbackCompIso h' h).hom.app K) := by
  have := isIso_squareBaseChange sqr hXqc hXqs hYqs hY'qc hY'qs hTr
  have := isIso_squareBaseChange sql hX'qc hX'qs hY'qs hY''qc hY''qs hTl
  have := isIso_squareBaseChange (sql.paste_horiz sqr) hXqc hXqs hYqs hY''qc hY''qs
    (torIndependent_rectangle_horizontal sqr hTr hTl)
  exact RightAdjointBaseChange.map_app_horizontal _ _ _ _ _ _ _ _ _ _ _ _
    (quasicoherentDerivedModulePullbackCompIso h' h)
    (quasicoherentDerivedModulePullbackCompIso g' g)
    (quasicoherentDerivedBaseChange_horizontal f f' f'' g g' h h' sqr.w sql.w _ _ _ _ _ _) K

end Horizontal

end AlgebraicGeometry.Space

end
