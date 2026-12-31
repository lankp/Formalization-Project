/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EventualLimitProperties/Immersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.ClosedImmersionDescent

/-!
# Eventual immersions into a limit of schemes

Let `X = lim Xᵢ` be the limit of a directed inverse system of schemes over `S` with affine
transition morphisms. If `Y ⟶ X` is an immersion with `Y` quasi-compact and locally of finite type
over `S`, then `Y ⟶ Xᵢ` is an immersion for all sufficiently large `i`.

## Main results

* `AlgebraicGeometry.EventualLimit.eventually_isImmersion_comp_π_app`: the statement above.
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

/-- A quasi-compact subset of an open subscheme lies in a quasi-compact open contained in it. -/
lemma exists_isCompact_le_of_subset (X : Scheme.{u}) {K : Set X} (hK : IsCompact K)
    (O : X.Opens) (hKO : K ⊆ O) :
    ∃ U : X.Opens, IsCompact (U : Set X) ∧ K ⊆ U ∧ U ≤ O := by
  classical
  have hW : ∀ x ∈ K, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := fun _ hx ↦
    exists_isAffineOpen_mem_le (hKO hx)
  choose! W hWa hxW hWO using hW
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ (W x : Set X))
    (fun x hx ↦ (W x).isOpen.mem_nhds (hxW x hx))
  refine ⟨⨆ x ∈ t, W x, ?_, ?_, iSup₂_le fun x hx ↦ hWO x (htK x hx)⟩
  · simp only [TopologicalSpace.Opens.coe_iSup]
    exact t.isCompact_biUnion fun x hx ↦ (hWa x (htK x hx)).isCompact
  · simpa only [TopologicalSpace.Opens.coe_iSup] using hcov

section UniverseTiedIndex

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {S Y : Scheme.{u}} (D : Iᵒᵖ ⥤ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
  (c : Cone D) (hc : IsLimit c) (s : c.pt ⟶ S) (f : Y ⟶ c.pt)

include hc in
/-- An immersion of a quasi-compact scheme into the limit is a closed immersion into the preimage of
a quasi-compact open of some stage. -/
private lemma exists_isClosedImmersion_lift
    [∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op)] [CompactSpace Y]
    [IsImmersion f] :
    ∃ (k : I) (V : (D.obj (op k)).Opens) (f' : Y ⟶ c.π.app (op k) ⁻¹ᵁ V),
      IsCompact (V : Set (D.obj (op k))) ∧ IsClosedImmersion f' ∧ f' ≫ Scheme.Opens.ι _ = f := by
  have : ∀ {a b : Iᵒᵖ} (g : a ⟶ b), IsAffineHom (D.map g) := fun g ↦ isAffineHom_map D g
  obtain ⟨U, hUc, hRU, hUO⟩ := exists_isCompact_le_of_subset c.pt
    (isCompact_range f.continuous) f.coborderRange subset_coborder
  obtain ⟨⟨k⟩, V, hVc, rfl⟩ := exists_preimage_eq D c hc U hUc
  let f' : Y ⟶ c.π.app (op k) ⁻¹ᵁ V :=
    IsOpenImmersion.lift (c.π.app (op k) ⁻¹ᵁ V).ι f (by rwa [Scheme.Opens.range_ι])
  have hf' : f' ≫ (c.π.app (op k) ⁻¹ᵁ V).ι = f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨k, V, f', hVc, ?_, hf'⟩
  have hcl : f' ≫ c.pt.homOfLE hUO = f.liftCoborder := by
    apply (cancel_mono f.coborderRange.ι).1
    rw [Category.assoc, Scheme.homOfLE_ι, hf', Scheme.Hom.liftCoborder_ι]
  have : IsClosedImmersion (f' ≫ c.pt.homOfLE hUO) := by
    rw [hcl]
    infer_instance
  exact IsClosedImmersion.of_comp f' (c.pt.homOfLE hUO)

omit [Nonempty I] [IsDirected I (· ≤ ·)] in
private lemma isImmersion_comp_ι_comp_π_app {k : I} (V : (D.obj (op k)).Opens)
    (f' : Y ⟶ c.π.app (op k) ⁻¹ᵁ V) (o : Over (op k))
    [IsClosedImmersion (f' ≫ (preimageCone D c (op k) V).π.app o)] :
    IsImmersion (f' ≫ (c.π.app (op k) ⁻¹ᵁ V).ι ≫ c.π.app o.left) := by
  have h : (preimageCone D c (op k) V).π.app o ≫ (preimageDiagramι D (op k) V).app o =
      (c.π.app (op k) ⁻¹ᵁ V).ι ≫ c.π.app o.left := Scheme.Hom.resLE_comp_ι _ _
  exact (Category.assoc _ _ _).trans (congrArg (f' ≫ ·) h) ▸
    (inferInstance : IsImmersion ((f' ≫ (preimageCone D c (op k) V).π.app o) ≫
      (preimageDiagramι D (op k) V).app o))

include hc in
/-- A closed immersion of `Y` into the preimage of a quasi-compact open `V` of a stage in the limit
gives, for `Y` locally of finite type, an immersion into every late stage. -/
private lemma eventually_isImmersion_of_isClosedImmersion
    (hcomm : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    [∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op)]
    {k : I} {V : (D.obj (op k)).Opens} (hV : IsCompact (V : Set (D.obj (op k))))
    (f' : Y ⟶ c.π.app (op k) ⁻¹ᵁ V) [IsClosedImmersion f']
    [LocallyOfFiniteType (f' ≫ (c.π.app (op k) ⁻¹ᵁ V).ι ≫ s)] :
    ∀ᶠ i in atTop, IsImmersion (f' ≫ (c.π.app (op k) ⁻¹ᵁ V).ι ≫ c.π.app (op i)) := by
  have : ∀ {a b : Iᵒᵖ} (g : a ⟶ b), IsAffineHom (D.map g) := fun g ↦ isAffineHom_map D g
  let E := limitTailOverEquiv k
  have : Nonempty (LimitTail I k) := ⟨⟨k, le_rfl⟩⟩
  have : IsDirected (LimitTail I k) (· ≤ ·) := DCAG.Order.isDirected_Ici k
  have : ∀ j : LimitTail I k, CompactSpace ((E.functor ⋙ preimageDiagram D (op k) V).obj (op j)) :=
    fun j ↦ isCompact_iff_compactSpace.mp ((D.map (E.functor.obj (op j)).hom).isCompact_preimage hV)
  have : ∀ ⦃i j : LimitTail I k⦄ (h : i ≤ j),
      IsAffineHom ((E.functor ⋙ preimageDiagram D (op k) V).map (homOfLE h).op) :=
    fun _ _ h ↦ inferInstanceAs
      (IsAffineHom ((preimageDiagram D (op k) V).map (E.functor.map (homOfLE h).op)))
  have hs (i : Iᵒᵖ) : c.π.app i ≫ t.app i = s := NatTrans.congr_app hcomm i
  have : @IsClosedImmersion Y ((preimageCone D c (op k) V).whisker E.functor).pt f' := ‹_›
  have : LocallyOfFiniteType (CategoryStruct.comp
      (Y := ((preimageCone D c (op k) V).whisker E.functor).pt) f' (Scheme.Opens.ι _ ≫ s)) := ‹_›
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 <| eventually_isClosedImmersion_comp_π_app
    (E.functor ⋙ preimageDiagram D (op k) V)
    (Functor.whiskerLeft E.functor
      (preimageDiagramι D (op k) V ≫ Functor.whiskerLeft (Over.forget (op k)) t))
    ((preimageCone D c (op k) V).whisker E.functor)
    ((isLimitPreimageCone D c hc (op k) V).whiskerEquivalence E)
    ((c.π.app (op k) ⁻¹ᵁ V).ι ≫ s) f' (by
      ext j : 2
      change (c.π.app (E.functor.obj j).left).resLE _ _ _ ≫ Scheme.Opens.ι _ ≫ t.app _ = _ ≫ s
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hs])
  refine eventually_atTop.2 ⟨j₀.1, fun i hi ↦ ?_⟩
  let j : LimitTail I k := ⟨i, j₀.2.trans hi⟩
  have : IsClosedImmersion (f' ≫ (preimageCone D c (op k) V).π.app (E.functor.obj (op j))) :=
    hj₀ j hi
  exact isImmersion_comp_ι_comp_π_app D c V f' (E.functor.obj (op j))

include hc in
/-- Let `X = lim Xᵢ` be the limit of a directed inverse system of schemes over `S` whose transition
morphisms are affine. If `f : Y ⟶ X` is an immersion, `Y` is quasi-compact and `Y` is locally of
finite type over `S`, then the composite `Y ⟶ Xᵢ` is an immersion for all sufficiently large `i`. -/
theorem eventually_isImmersion_comp_π_app
    (hcomm : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    [∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op)]
    [CompactSpace Y] [LocallyOfFiniteType (f ≫ s)] [IsImmersion f] :
    ∀ᶠ i in atTop, IsImmersion (f ≫ c.π.app (op i)) := by
  obtain ⟨k, V, f', hV, _, hf'⟩ := exists_isClosedImmersion_lift D c hc f
  have : LocallyOfFiniteType (f' ≫ (c.π.app (op k) ⁻¹ᵁ V).ι ≫ s) := by
    rw [reassoc_of% hf']
    infer_instance
  simpa only [reassoc_of% hf'] using
    eventually_isImmersion_of_isClosedImmersion D t c hc s hcomm hV f'

end UniverseTiedIndex

end EventualLimit

end AlgebraicGeometry
