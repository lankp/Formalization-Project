/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ProperLimitOfFiniteTypeOverZ.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Injectives.KInjective.SmallAcyclicComplexes
public import SchemeTheory.LimitsOfSchemes.GoodDiagramFromStep
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels

/-!
# A proper morphism as a limit of proper morphisms over bases of finite type over the integers

A proper morphism onto a quasi-compact and quasi-separated scheme is a directed inverse limit of
proper morphisms whose targets are of finite type over `ℤ`, with affine transition morphisms on
sources and targets.

## Main results

* `AlgebraicGeometry.exists_isLimit_isProper_finiteType_arrow`: the statement above.
* `AlgebraicGeometry.LimitNoetherianSituation.eventually_isProper_morphismAt`: the stages of a
  proper morphism over a limit of Noetherian schemes are proper at late stages.

## References

* [Stacks Project, Tag 0A0P](https://stacks.math.columbia.edu/tag/0A0P)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-! ### Directed preorders -/

/-- The opposite of a directed preorder is cofiltered or empty. -/
theorem isCofilteredOrEmpty_opposite_of_isDirected {I : Type u} [Preorder I]
    [IsDirected I (· ≤ ·)] : IsCofilteredOrEmpty Iᵒᵖ where
  cone_objs A B := by
    obtain ⟨k, hA, hB⟩ := @IsDirected.directed I (· ≤ ·) inferInstance A.unop B.unop
    exact ⟨op k, (homOfLE hA).op, (homOfLE hB).op, trivial⟩
  cone_maps A B g h := by
    refine ⟨A, 𝟙 A, ?_⟩
    simp only [Category.id_comp]
    exact Subsingleton.elim _ _

/-- A cofiltered category in one universe receives an initial functor from the opposite of a
directed preorder in that universe. -/
theorem exists_isDirectedOrder_initial {C : Type u} [Category.{u} C] [IsCofiltered C] :
    ∃ (K : Type u) (_ : Preorder K) (_ : Nonempty K) (_ : IsDirectedOrder K)
      (F : Kᵒᵖ ⥤ C), F.Initial := by
  let : IsFiltered Cᵒᵖ := inferInstance
  obtain ⟨K, hpo, hdir, hne, F, hfinal⟩ := IsFiltered.exists_directed Cᵒᵖ
  let : PartialOrder K := hpo
  let : IsDirected K (· ≤ ·) := hdir
  let : Nonempty K := hne
  let : F.Final := hfinal
  exact ⟨K, inferInstance, hne, IsFiltered.isDirectedOrder K,
    F.op ⋙ (opOpEquivalence C).functor,
    Functor.initial_comp_equivalence F.op (opOpEquivalence C).functor⟩

/-! ### Finite type over the integers for the stages of an image system -/

namespace LimitNoetherianSituation

namespace GoodDiagram

/-- The stages of the image system of a good diagram are of finite type over `ℤ` if the stages of
the base system are. -/
theorem finiteType_terminal_from_image {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : LimitNoetherianSituation.{u, u} I) {X : Scheme.{u}}
    {f : X ⟶ D.limitScheme} (G : GoodDiagram D f)
    (hlft : ∀ i : I, LocallyOfFiniteType (terminal.from (D.system.obj (op i))))
    (hqc : ∀ i : I, QuasiCompact (terminal.from (D.system.obj (op i))))
    (j : Over (op G.index)) :
    LocallyOfFiniteType (terminal.from ((stageMap G j).image)) ∧
      QuasiCompact (terminal.from ((stageMap G j).image)) := by
  have _hmlft : LocallyOfFiniteType G.modelMap := G.locallyOfFiniteType
  have _hmqc : QuasiCompact G.modelMap := G.quasiCompact
  have _hblft : LocallyOfFiniteType (terminal.from (D.system.obj j.left)) := hlft j.left.unop
  have _hbqc : QuasiCompact (terminal.from (D.system.obj j.left)) := hqc j.left.unop
  have hP : terminal.from (pullback (D.system.map j.hom) G.modelMap) =
      pullback.fst (D.system.map j.hom) G.modelMap ≫ terminal.from (D.system.obj j.left) :=
    terminalIsTerminal.hom_ext _ _
  have _hPlft : LocallyOfFiniteType
      (terminal.from (pullback (D.system.map j.hom) G.modelMap)) := by
    rw [hP]; infer_instance
  have _hPqc : QuasiCompact (terminal.from (pullback (D.system.map j.hom) G.modelMap)) := by
    rw [hP]; infer_instance
  have hι : terminal.from ((stageMap G j).image) =
      (stageMap G j).imageι ≫ terminal.from (pullback (D.system.map j.hom) G.modelMap) :=
    terminalIsTerminal.hom_ext _ _
  exact ⟨by rw [hι]; infer_instance, by rw [hι]; infer_instance⟩

end GoodDiagram

/-! ### Eventual properness -/

/-- The components of a morphism of the image systems of two good diagrams which induces a proper
morphism on the limits are proper at all late stages. -/
@[stacks 0CNV]
theorem eventually_isProper_morphismAt {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : LimitNoetherianSituation.{u, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    [QuasiSeparated pX] [LocallyOfFiniteType pX] [QuasiCompact pX]
    [QuasiSeparated pY] [LocallyOfFiniteType pY] [QuasiCompact pY]
    [IsProper f] [CompactSpace D.limitScheme] [QuasiSeparatedSpace D.limitScheme]
    (GX : GoodDiagram D pX) (GY : GoodDiagram D pY)
    (i₀ : I) (hX : GX.index ≤ i₀) (hY : GY.index ≤ i₀)
    (F : MorphismAt D f GX GY i₀ hX hY) :
    ∃ (i₃ : I) (_ : i₀ ≤ i₃),
      ∀ (j : Over (op i₀)), i₃ ≤ unop j.left → IsProper (F.maps.app j) := by
  have _hFS : FinallySmall.{u} I := finallySmall_of_essentiallySmall I
  have _hYc : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace pY
  have _hYq : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated pY
  obtain ⟨X', g, ι, hι, hιg, hprop, hfp⟩ := exists_isClosedImmersion_isProper_finitePresentation f
  obtain ⟨j, Z, hZ, hpZ, hIso⟩ := exists_isProper_imageSystem_model D g hfp GY
  exact eventually_isProper_morphismAt_of_exists_properModel D f hf GX GY i₀ hX hY F
    ⟨X', g, ι, hι, hιg, GoodDiagram.ofStage GY j, Z, hZ, hpZ, hIso⟩

end LimitNoetherianSituation

/-! ### The limit of proper morphisms -/

/-- A morphism of diagrams as a diagram of arrows. -/
private def arrowDiagram {K : Type*} [Category K] {C : Type*} [Category C] {A B : K ⥤ C}
    (φ : A ⟶ B) : K ⥤ Arrow C where
  obj j := Arrow.mk (φ.app j)
  map g := Arrow.homMk' (A.map g) (B.map g) (φ.naturality g)

/-- The limit of a morphism of diagrams is the limit of the diagram of its components. -/
private theorem exists_isLimit_arrowDiagram {K : Type*} [Category K] {C : Type*} [Category C]
    {A B : K ⥤ C} (φ : A ⟶ B) {a : Cone A} {b : Cone B} (ha : IsLimit a) (hb : IsLimit b)
    (f : a.pt ⟶ b.pt) (h : ∀ j, a.π.app j ≫ φ.app j = f ≫ b.π.app j) :
    ∃ c : Cone (arrowDiagram φ), Nonempty (IsLimit c) ∧ Nonempty (c.pt ≅ Arrow.mk f) := by
  let c : Cone (arrowDiagram φ) :=
    { pt := Arrow.mk f
      π :=
        { app j := Arrow.homMk' (a.π.app j) (b.π.app j) (h j)
          naturality j k g := Arrow.hom_ext _ _
            ((Category.id_comp (a.π.app k)).trans (a.w g).symm)
            ((Category.id_comp (b.π.app k)).trans (b.w g).symm) } }
  have hl : Arrow.leftFunc.mapCone c = a := rfl
  have hr : Arrow.rightFunc.mapCone c = b := rfl
  exact ⟨c, ⟨Comma.fstSndJointlyReflectLimit (hl.symm ▸ ha) (hr.symm ▸ hb)⟩, ⟨Iso.refl _⟩⟩

/-- A proper morphism onto a quasi-compact and quasi-separated scheme is the limit, over a directed
set, of an inverse system of proper morphisms whose targets are of finite type over `ℤ` and whose
transition morphisms are affine on sources and targets. -/
@[stacks 0A0P]
theorem exists_isLimit_isProper_finiteType_arrow
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
      (D : Iᵒᵖ ⥤ Arrow Scheme.{u}) (c : Cone D),
      (∀ i, IsProper (D.obj i).hom) ∧
      (∀ i,
        LocallyOfFiniteType (terminal.from (D.obj i).right) ∧
          QuasiCompact (terminal.from (D.obj i).right)) ∧
      (∀ {i j : Iᵒᵖ} (g : i ⟶ j),
        IsAffineHom (D.map g).left ∧ IsAffineHom (D.map g).right) ∧
      Nonempty (IsLimit c) ∧ Nonempty (c.pt ≅ Arrow.mk f) := by
  obtain ⟨J, _, _, _, B, hBS, hBlft⟩ := exists_limitNoetherianSituation S
  subst hBS
  have hBqc (i : J) : QuasiCompact (terminal.from (B.system.obj (op i))) :=
    have := B.noetherian i; inferInstance
  obtain ⟨GX⟩ := LimitNoetherianSituation.nonempty_goodDiagram B f
  obtain ⟨GY⟩ := LimitNoetherianSituation.nonempty_goodDiagram_id B
  have hf : f ≫ 𝟙 B.limitScheme = f := Category.comp_id f
  have hlX := LimitNoetherianSituation.GoodDiagram.isLimitImageCone B f GX
  have hlY := LimitNoetherianSituation.GoodDiagram.isLimitImageCone B (𝟙 B.limitScheme) GY
  obtain ⟨i₀, hX, hY, ⟨M⟩⟩ := B.exists_morphismAt_of_isLimit f hf GX GY hlX
  obtain ⟨i₃, hi₃, hproper⟩ := B.eventually_isProper_morphismAt f hf GX GY i₀ hX hY M
  have : IsCofilteredOrEmpty (Jᵒᵖ) := isCofilteredOrEmpty_opposite_of_isDirected
  obtain ⟨K, _, hK, hK', E, _⟩ := exists_isDirectedOrder_initial (C := Over (op i₃))
  let R : Over (op i₃) ⥤ Over (op i₀) := Over.map ((homOfLE hi₃).op)
  let HX : Over (op i₀) ⥤ Over (op GX.index) := Over.map ((homOfLE hX).op)
  let HY : Over (op i₀) ⥤ Over (op GY.index) := Over.map ((homOfLE hY).op)
  have : R.Initial := Over.initial_map _
  have : HX.Initial := Over.initial_map _
  have : HY.Initial := Over.initial_map _
  obtain ⟨c, hc, hf⟩ := exists_isLimit_arrowDiagram (Functor.whiskerLeft (E ⋙ R) M.maps)
    ((Functor.Initial.isLimitWhiskerEquiv (E ⋙ R) _).symm
      ((Functor.Initial.isLimitWhiskerEquiv HX _).symm hlX))
    ((Functor.Initial.isLimitWhiskerEquiv (E ⋙ R) _).symm
      ((Functor.Initial.isLimitWhiskerEquiv HY _).symm hlY)) f
    fun j ↦ M.induces (R.obj (E.obj j))
  exact ⟨K, inferInstance, hK, hK', _, c,
    fun j ↦ hproper (R.obj (E.obj j)) (leOfHom (E.obj j).hom.unop),
    fun j ↦ LimitNoetherianSituation.GoodDiagram.finiteType_terminal_from_image B GY hBlft hBqc _,
    fun g ↦ ⟨LimitNoetherianSituation.GoodDiagram.isAffineHom_imageSystem GX hX (R.map (E.map g)),
      LimitNoetherianSituation.GoodDiagram.isAffineHom_imageSystem GY hY (R.map (E.map g))⟩, hc, hf⟩

end AlgebraicGeometry

end
