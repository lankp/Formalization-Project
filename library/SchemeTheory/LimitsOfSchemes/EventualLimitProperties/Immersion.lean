/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EventualLimitProperties/Immersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.ClosedImmersionDescent

/-!
# Eventual immersions into a limit of schemes

Let `X = lim Xᵢ` be the limit of a directed inverse system of schemes over a base scheme `S`
whose transition morphisms are affine, with the stages only assumed quasi-separated (not
quasi-compact). If `Y ⟶ X` is an immersion, `Y` is locally of finite type over `S` and `Y` is
quasi-compact, then `Y ⟶ Xᵢ` is an immersion for all sufficiently large `i`.

## Main results

* `AlgebraicGeometry.EventualLimit.exists_isCompact_le_of_subset`: a quasi-compact subset of an
  open subscheme lies in a quasi-compact open contained in it.
* `AlgebraicGeometry.EventualLimit.eventually_isImmersion_comp_π_app`: the same conclusion for an
  index type in the universe of the schemes, where Mathlib's `exists_preimage_eq` applies and the
  quasi-separatedness of the stages is not needed.

## Implementation notes

Unlike Stacks 081B (1) (closed immersions, carried by
`AlgebraicGeometry.EventualLimit.eventually_isClosedImmersion_comp_π_app`), the stages here are
not assumed quasi-compact, so a stage cannot in general be covered by finitely many affine opens.
What *is* quasi-compact is `Y`, and an immersion `f : Y ⟶ X` factors, by Stacks 0E2L
(`AlgebraicGeometry.isImmersion_iff_exists`), as a closed immersion into an open `U ⊆ X` followed
by the inclusion of that open, with `U` any open containing the range of `f` and contained in its
`coborderRange`. Covering `Y` by finitely many affine opens of `X`, each placed inside the
`coborderRange` by the basis of affine opens, produces such a `U` which is moreover
quasi-compact, being a finite union of affine opens. Stacks 01Z4 (1), freed from Mathlib's
restriction tying the index-object universe to the scheme universe (reproved here as
`AlgebraicGeometry.EventualLimit.exists_preimage_eq_free`, via a basis of preimages of affine
opens, `AlgebraicGeometry.EventualLimit.isBasis_preimage_isAffineOpen`), then exhibits `U` as
the preimage of a quasi-compact open `U₀` of some stage `j₀`, and `U₀`, being quasi-compact, is
covered by finitely many affine opens, each amenable to the affine-local argument of
Tag 081B (1).

The two directions of transporting closedness between a double restriction `f ∣_ U ∣_ (U.ι⁻¹ᵁW)`
and the direct restriction `f ∣_ W` for `W ≤ U`, via the isomorphism
`AlgebraicGeometry.morphismRestrictRestrict`, are used twice with the roles of `U` and `W`
reversed: once to push the affine-local closed immersions down from the ambient `X` to the
individual charts of `U₀` (as in Tag 081B (1)), and once to push them back up to a single closed
immersion onto the quasi-compact preimage of `U₀` at a late enough stage, from which the
immersion property of the whole map at that stage follows by composing with the open immersion
of that preimage into the stage — `AlgebraicGeometry.IsImmersion` being closed under composition,
unlike `AlgebraicGeometry.IsClosedImmersion`, this final step needs no covering of the whole
stage.

## References

* [Stacks Project, Tag 081B](https://stacks.math.columbia.edu/tag/081B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Opposite TopologicalSpace
open scoped Set.Notation

universe u v w

namespace AlgebraicGeometry

namespace EventualLimit

/-- A point of an open subscheme lies in an affine open contained in that subscheme. -/
private lemma exists_isAffineOpen_mem_le {X : Scheme.{u}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx O.isOpen
  exact ⟨W, hW, hxW, hWO⟩

/-- A quasi-compact subset of an open subscheme of a scheme lies in a quasi-compact open
contained in that open subscheme: it is covered by finitely many affine opens contained in it. -/
lemma exists_isCompact_le_of_subset (X : Scheme.{u}) {K : Set X} (hK : IsCompact K)
    (O : X.Opens) (hKO : K ⊆ O) :
    ∃ U : X.Opens, IsCompact (U : Set X) ∧ K ⊆ U ∧ U ≤ O := by
  classical
  have hW : ∀ x ∈ K, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := fun _ hx =>
    exists_isAffineOpen_mem_le (hKO hx)
  choose! W hWa hxW hWO using hW
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => (W x : Set X))
    (fun x hx => (W x).isOpen.mem_nhds (hxW x hx))
  refine ⟨⨆ x ∈ t, W x, ?_, ?_, iSup₂_le fun x hx => hWO x (htK x hx)⟩
  · simp only [TopologicalSpace.Opens.coe_iSup]
    exact t.isCompact_biUnion fun x hx => (hWa x (htK x hx)).isCompact
  · simpa only [TopologicalSpace.Opens.coe_iSup] using hcov

/-! ### The eventual immersion, for an index in the universe of the schemes -/

section UniverseTiedIndex

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {S Y : Scheme.{u}} (D : Iᵒᵖ ⥤ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
  (c : Cone D) (hc : IsLimit c) (s : c.pt ⟶ S) (f : Y ⟶ c.pt)

include hc in
/-- Let `X = lim Xᵢ` be the limit of a directed inverse system of schemes over `S` whose
transition morphisms are affine.  If `f : Y ⟶ X` is an immersion, `Y` is quasi-compact and `Y`
is locally of finite type over `S`, then the composite `Y ⟶ Xᵢ` is an immersion for all
sufficiently large `i`.  This is Stacks 081B, part (2), with the quasi-separatedness of the
stages dropped. -/
theorem eventually_isImmersion_comp_π_app
    (hcomm : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    [∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op)]
    [CompactSpace Y] [LocallyOfFiniteType (f ≫ s)] [IsImmersion f] :
    ∀ᶠ i in atTop, IsImmersion (f ≫ c.π.app (op i)) := by
  classical
  have : ∀ {a b : Iᵒᵖ} (g : a ⟶ b), IsAffineHom (D.map g) := fun g => isAffineHom_map D g
  -- A quasi-compact open of the limit in which `Y` is closed, and its descent to a stage.
  obtain ⟨U, hUc, hRU, hUO⟩ := exists_isCompact_le_of_subset c.pt
    (isCompact_range f.continuous) f.coborderRange subset_coborder
  obtain ⟨⟨k⟩, V, hVc, hV⟩ := exists_preimage_eq D c hc U hUc
  let W : c.pt.Opens := c.π.app (op k) ⁻¹ᵁ V
  have hRW : Set.range f ⊆ W := by
    change Set.range f ⊆ ((c.π.app (op k) ⁻¹ᵁ V : c.pt.Opens) : Set c.pt)
    rwa [hV]
  -- The system of preimages of `V` in the stages above `k`, indexed by the tail above `k`.
  let E := limitTailOverEquiv k
  let D' := E.functor ⋙ preimageDiagram D (op k) V
  let c' : Cone D' := (preimageCone D c (op k) V).whisker E.functor
  have hc' : IsLimit c' :=
    (isLimitPreimageCone D c hc (op k) V).whiskerEquivalence E
  -- The open immersion of the cone point of `c'`, which is `W`, into the limit.
  let ιW : c'.pt ⟶ c.pt := W.ι
  have : IsOpenImmersion ιW := inferInstanceAs (IsOpenImmersion W.ι)
  let f' : Y ⟶ c'.pt := IsOpenImmersion.lift ιW f (by
    rwa [show Set.range ιW = (W : Set c.pt) from Scheme.Opens.range_ι W])
  have hf' : f' ≫ ιW = f := IsOpenImmersion.lift_fac _ _ _
  have hWO : W ≤ f.coborderRange := by
    change c.π.app (op k) ⁻¹ᵁ V ≤ f.coborderRange
    rwa [hV]
  let ιO : c'.pt ⟶ f.coborderRange := c.pt.homOfLE hWO
  have hcl : f' ≫ ιO = f.liftCoborder := by
    apply (cancel_mono f.coborderRange.ι).1
    rw [Category.assoc, show ιO ≫ f.coborderRange.ι = ιW from Scheme.homOfLE_ι _ _, hf',
      Scheme.Hom.liftCoborder_ι]
  have : IsOpenImmersion ιO := inferInstanceAs (IsOpenImmersion (c.pt.homOfLE hWO))
  have : IsClosedImmersion (f' ≫ ιO) := by
    rw [hcl]
    infer_instance
  have : IsClosedImmersion f' := IsClosedImmersion.of_comp f' ιO
  let t' : D' ⟶ (Functor.const (LimitTail I k)ᵒᵖ).obj S :=
    { app := fun j => (preimageDiagramι D (op k) V).app (E.functor.obj j) ≫
        t.app (E.functor.obj j).left
      naturality := fun j j' φ => by
        change ((preimageDiagram D (op k) V).map (E.functor.map φ) ≫
            (preimageDiagramι D (op k) V).app (E.functor.obj j')) ≫ t.app _ =
          ((preimageDiagramι D (op k) V).app (E.functor.obj j) ≫ t.app _) ≫ 𝟙 S
        have h2 : (Over.forget (op k) ⋙ D).map (E.functor.map φ) ≫ t.app _ = t.app _ :=
          (t.naturality (E.functor.map φ).left).trans (Category.comp_id _)
        rw [(preimageDiagramι D (op k) V).naturality (E.functor.map φ), Category.assoc, h2]
        exact (Category.comp_id _).symm }
  let s' : c'.pt ⟶ S := ιW ≫ s
  have hcomm' : c'.π ≫ t' = (Functor.const (LimitTail I k)ᵒᵖ).map s' := by
    refine NatTrans.ext (funext fun j => ?_)
    have h : c.π.app (E.functor.obj j).left ≫ t.app (E.functor.obj j).left = s := by
      simpa using congrArg (fun η => η.app (E.functor.obj j).left) hcomm
    change (c.π.app (E.functor.obj j).left).resLE _ _ _ ≫
        (Scheme.Opens.ι _ ≫ t.app (E.functor.obj j).left) = (W.ι ≫ s) ≫ 𝟙 S
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, h, Category.comp_id]
  have : ∀ j : LimitTail I k, CompactSpace (D'.obj (op j)) := fun j =>
    isCompact_iff_compactSpace.mp
      (QuasiCompact.isCompact_preimage (f := D.map (E.functor.obj (op j)).hom) _ V.2 hVc)
  have : ∀ ⦃i j : LimitTail I k⦄ (h : i ≤ j), IsAffineHom (D'.map (homOfLE h).op) :=
    fun _ _ h => inferInstanceAs
      (IsAffineHom ((preimageDiagram D (op k) V).map (E.functor.map (homOfLE h).op)))
  have : Nonempty (LimitTail I k) := ⟨⟨k, le_rfl⟩⟩
  have : IsDirected (LimitTail I k) (· ≤ ·) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨m, hxm, hym⟩ := IsDirected.directed (r := (· ≤ ·)) x.1 y.1
    exact ⟨⟨m, x.2.trans hxm⟩, hxm, hym⟩
  have hfs : f' ≫ s' = f ≫ s := by
    rw [← hf', Category.assoc]
  have : LocallyOfFiniteType (f' ≫ s') := by
    rw [hfs]
    infer_instance
  have hres := eventually_isClosedImmersion_comp_π_app D' t' c' hc' s' f' hcomm'
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hres
  refine eventually_atTop.2 ⟨j₀.1, fun i hi => ?_⟩
  let j : LimitTail I k := ⟨i, j₀.2.trans hi⟩
  have : IsClosedImmersion (f' ≫ c'.π.app (op j)) := hj₀ j hi
  let ιj : D'.obj (op j) ⟶ D.obj (op i) := (preimageDiagramι D (op k) V).app (E.functor.obj (op j))
  have : IsOpenImmersion ιj := inferInstanceAs
    (IsOpenImmersion ((preimageDiagramι D (op k) V).app (E.functor.obj (op j))))
  have h3 : c'.π.app (op j) ≫ ιj = ιW ≫ c.π.app (op i) := Scheme.Hom.resLE_comp_ι _ _
  have heq : f ≫ c.π.app (op i) = (f' ≫ c'.π.app (op j)) ≫ ιj := by
    rw [Category.assoc, h3, ← Category.assoc, hf']
  rw [heq]
  infer_instance

end UniverseTiedIndex

end EventualLimit

end AlgebraicGeometry

end
