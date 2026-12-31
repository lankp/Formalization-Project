/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SheavesOnSpaces.SchemeModuleGlue.Chart
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Glueing data for modules from comparisons over a refinement

A `ChartGlueData` asks for comparison isomorphisms of the chart modules over every open contained in
two charts. Here they are glued from isomorphisms over the members of a family of opens which
refines the charts and its own pairwise intersections. The inverse images of the affine opens of a
base form such a family for a relative projective spectrum.

## Main definitions

* `IsRefinedBy`: an open is covered by the members of a family contained in it.
* `RefinementData`: charts, chart modules and comparison isomorphisms over the members of a
  refinement.
* `RefinementData.trans`: the comparison over an open contained in two charts.
* `RefinementData.toChartGlueData`: the glueing datum.

## Main results

* `RefinementData.trans_app_of_le`: over an open contained in a member of the refinement the glued
  comparison is that of the member.
* `RefinementData.trans_map`, `RefinementData.trans_trans`: compatibility with restriction, and the
  cocycle condition.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ChartTransNonNested

/-- The module on a chart, pushed forward to the ambient scheme and read as a presheaf of
`𝒪_X`-modules. An abbreviation, so that sections over `V` are sections of the chart module over the
preimage of `V`. -/
abbrev pushforwardVal {X Y : Scheme.{u}} (f : Y ⟶ X) (M : Y.Modules) :
    PresheafOfModules.{u} X.ringCatSheaf.obj :=
  ((Scheme.Modules.pushforward f).obj M).val

/-! ### Cofinality of a family of opens -/

/-- An open is refined by a family of opens when it is covered by the members of the family
contained in it. -/
def IsRefinedBy {X : Scheme.{u}} {κ : Type u} (L : κ → X.Opens) (T : X.Opens) : Prop :=
  T ≤ ⨆ m : {m : κ // L m ≤ T}, L m.1

/-- A family that refines its own pairwise intersections refines the intersection of any two opens
it refines. -/
theorem IsRefinedBy.inf {X : Scheme.{u}} {κ : Type u} {L : κ → X.Opens}
    (hL : ∀ k k' : κ, IsRefinedBy L (L k ⊓ L k')) {T T' : X.Opens}
    (hT : IsRefinedBy L T) (hT' : IsRefinedBy L T') : IsRefinedBy L (T ⊓ T') := by
  rintro x ⟨hxT, hxT'⟩
  obtain ⟨m, hm⟩ := Opens.mem_iSup.mp (hT hxT)
  obtain ⟨m', hm'⟩ := Opens.mem_iSup.mp (hT' hxT')
  obtain ⟨n, hn⟩ := Opens.mem_iSup.mp (hL m.1 m'.1 ⟨hm, hm'⟩)
  exact Opens.mem_iSup.mpr ⟨⟨n.1, n.2.trans (inf_le_inf m.2 m'.2)⟩, hn⟩

/-- For a morphism `f : X ⟶ S` and an open `T` of `S`, the inverse images of the affine opens of `S`
refine `f ⁻¹ᵁ T`. -/
theorem isRefinedBy_preimage_affineOpens {X S : Scheme.{u}} (f : X ⟶ S) (T : S.Opens) :
    IsRefinedBy (fun W : S.affineOpens ↦ f ⁻¹ᵁ (W.1 : S.Opens)) (f ⁻¹ᵁ T) := by
  intro x hx
  obtain ⟨W, hWmem, hxW, hWT⟩ :=
    Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (show f.base x ∈ T from hx)
  exact Opens.mem_iSup.mpr ⟨⟨⟨W, hWmem⟩, fun _ hy ↦ hWT hy⟩, hxW⟩

/-- The inverse images of the affine opens of `S` refine the intersection of any two of them. -/
theorem isRefinedBy_inf_preimage_affineOpens {X S : Scheme.{u}} (f : X ⟶ S)
    (W W' : S.affineOpens) :
    IsRefinedBy (fun W : S.affineOpens ↦ f ⁻¹ᵁ (W.1 : S.Opens))
      (f ⁻¹ᵁ (W.1 : S.Opens) ⊓ f ⁻¹ᵁ (W'.1 : S.Opens)) :=
  (isRefinedBy_preimage_affineOpens f ((W.1 : S.Opens) ⊓ (W'.1 : S.Opens)) :
    IsRefinedBy _ (f ⁻¹ᵁ ((W.1 : S.Opens) ⊓ (W'.1 : S.Opens))))

/-- Charts with their modules, a refinement of the chart opens, and over each member of the
refinement below two charts an isomorphism between the sections of the two chart modules, compatible
with composition and with shrinking the member. -/
structure RefinementData (X : Scheme.{u}) {ι : Type u} (U : ι → X.Opens) where
  /-- The `i`-th chart. -/
  chart (i : ι) : Scheme.{u}
  /-- The morphism from the `i`-th chart to `X`. -/
  hom (i : ι) : chart i ⟶ X
  /-- The sheaf of modules carried by the `i`-th chart. -/
  sheaf (i : ι) : (chart i).Modules
  /-- The index type of the refinement. -/
  κ : Type u
  /-- The refinement: a family of opens of `X`. -/
  L : κ → X.Opens
  /-- Each chart open is covered by the members of the refinement contained in it. -/
  isRefinedBy_chartOpen (i : ι) : IsRefinedBy L (U i)
  /-- So is the meet of any two members of the refinement. -/
  isRefinedBy_inf (k k' : κ) : IsRefinedBy L (L k ⊓ L k')
  /-- The comparison isomorphism over a member of the refinement lying below two chart opens. -/
  loc (k : κ) (i j : ι) (hi : L k ≤ U i) (hj : L k ≤ U j) :
    TopCat.Sheaf.LocalModuleEquiv (pushforwardVal (hom i) (sheaf i))
      (pushforwardVal (hom j) (sheaf j)) (L k)
  /-- The cocycle condition over a single member of the refinement. -/
  loc_comp (k : κ) (i j l : ι) (hi : L k ≤ U i) (hj : L k ≤ U j) (hl : L k ≤ U l)
    (V : X.Opens) (hV : V ≤ L k) (s : (pushforwardVal (hom i) (sheaf i)).obj (op V)) :
    (loc k j l hj hl).app V hV ((loc k i j hi hj).app V hV s)
      = (loc k i l hi hl).app V hV s
  /-- Shrinking a member of the refinement does not change the comparison. -/
  loc_mono (k k' : κ) (i j : ι) (hkk' : L k ≤ L k') (hi : L k' ≤ U i) (hj : L k' ≤ U j)
    (V : X.Opens) (hV : V ≤ L k) (s : (pushforwardVal (hom i) (sheaf i)).obj (op V)) :
    (loc k i j (hkk'.trans hi) (hkk'.trans hj)).app V hV s
      = (loc k' i j hi hj).app V (hV.trans hkk') s

namespace RefinementData

variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (G : RefinementData X U)

/-- The pushforward of the `i`-th chart module is a sheaf. -/
theorem isSheaf_pushforwardVal (i : ι) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (pushforwardVal (G.hom i) (G.sheaf i)).presheaf :=
  ((Scheme.Modules.pushforward (G.hom i)).obj (G.sheaf i)).isSheaf

/-! ### The covering family for a pair of chart opens -/

/-- The members of the refinement contained in both `U i` and `U j`. -/
abbrev pairIndex (i j : ι) : Type u := {m : G.κ // G.L m ≤ U i ⊓ U j}

/-- The comparison isomorphisms over the members of the refinement below both `U i` and `U j`. -/
noncomputable def pairLoc (i j : ι) (m : G.pairIndex i j) :
    TopCat.Sheaf.LocalModuleEquiv (pushforwardVal (G.hom i) (G.sheaf i))
      (pushforwardVal (G.hom j) (G.sheaf j)) (G.L m.1) :=
  G.loc m.1 i j (m.2.trans inf_le_left) (m.2.trans inf_le_right)

/-- The refinement refines the meet of two chart opens. -/
theorem isRefinedBy_inf_chartOpens (i j : ι) : IsRefinedBy G.L (U i ⊓ U j) :=
  (G.isRefinedBy_chartOpen i).inf G.isRefinedBy_inf (G.isRefinedBy_chartOpen j)

/-- The members of the refinement contained in both `U i` and `U j` cover `U i ⊓ U j`. -/
theorem le_iSup_pairIndex (i j : ι) :
    U i ⊓ U j ≤ ⨆ m : G.pairIndex i j, G.L m.1 :=
  G.isRefinedBy_inf_chartOpens i j

/-- The comparisons over two members of the refinement agree on every open contained in both. -/
theorem pairLoc_app_eq (i j : ι) (m m' : G.pairIndex i j) (V : X.Opens)
    (hm : V ≤ G.L m.1) (hm' : V ≤ G.L m'.1)
    (s : (pushforwardVal (G.hom i) (G.sheaf i)).obj (op V)) :
    (G.pairLoc i j m).app V hm s = (G.pairLoc i j m').app V hm' s := by
  -- over `V ⊓ L n` with `L n ≤ L m`, the restriction of the comparison for `m` is `loc n`
  have key := fun (m : G.pairIndex i j) (hm : V ≤ G.L m.1) (n : G.κ) (hn : G.L n ≤ G.L m.1) ↦
    ((G.pairLoc i j m).naturality hm (inf_le_left : V ⊓ G.L n ≤ V) s).symm.trans
      (G.loc_mono n m.1 i j hn (m.2.trans inf_le_left) (m.2.trans inf_le_right)
        (V ⊓ G.L n) inf_le_right _).symm
  exact TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (G.isSheaf_pushforwardVal j)
    (fun n : {n : G.κ // G.L n ≤ G.L m.1 ⊓ G.L m'.1} ↦ V ⊓ G.L n.1)
    (fun _ ↦ inf_le_left)
    (TopCat.Sheaf.le_iSup_inf_of_le ((le_inf hm hm').trans (G.isRefinedBy_inf m.1 m'.1)))
    fun n ↦ (key m hm n.1 (n.2.trans inf_le_left)).trans
      (key m' hm' n.1 (n.2.trans inf_le_right)).symm

/-! ### The non-nested comparison -/

/-- The glued comparison, as a local isomorphism on `U i ⊓ U j`. -/
noncomputable def transEquiv (i j : ι) :
    TopCat.Sheaf.LocalModuleEquiv (pushforwardVal (G.hom i) (G.sheaf i))
      (pushforwardVal (G.hom j) (G.sheaf j)) (U i ⊓ U j) :=
  TopCat.Sheaf.LocalModuleEquiv.glueLE (G.isSheaf_pushforwardVal i) (G.isSheaf_pushforwardVal j)
    (G.pairLoc i j) (G.pairLoc_app_eq i j) (G.le_iSup_pairIndex i j)

/-- The comparison of two chart modules over an open `V` contained in `U i` and `U j`: an
isomorphism of `𝒪_X(V)`-modules between the sections over the preimages of `V`, glued from those
over the members of the refinement. -/
noncomputable def trans (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) :
    (pushforwardVal (G.hom i) (G.sheaf i)).obj (op V) ≃ₗ[X.ringCatSheaf.obj.obj (op V)]
      (pushforwardVal (G.hom j) (G.sheaf j)).obj (op V) :=
  (G.transEquiv i j).app V (le_inf hi hj)

/-- Over an open contained in a member of the refinement, the glued comparison is that of the
member. -/
theorem trans_app_of_le (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j)
    (k : G.κ) (hk : G.L k ≤ U i ⊓ U j) (hV : V ≤ G.L k)
    (s : (pushforwardVal (G.hom i) (G.sheaf i)).obj (op V)) :
    G.trans i j hi hj s
      = (G.loc k i j (hk.trans inf_le_left) (hk.trans inf_le_right)).app V hV s :=
  TopCat.Sheaf.LocalModuleEquiv.glueLE_app_of_le (G.isSheaf_pushforwardVal i)
    (G.isSheaf_pushforwardVal j) (G.pairLoc i j) (G.pairLoc_app_eq i j)
    (G.le_iSup_pairIndex i j) (i := ⟨k, hk⟩) (le_inf hi hj) hV s

/-- The glued comparison commutes with restriction. -/
theorem trans_map (i j : ι) {V W : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hWV : W ≤ V)
    (s : (pushforwardVal (G.hom i) (G.sheaf i)).obj (op V)) :
    G.trans i j (hWV.trans hi) (hWV.trans hj)
        ((pushforwardVal (G.hom i) (G.sheaf i)).resLE hWV s)
      = (pushforwardVal (G.hom j) (G.sheaf j)).resLE hWV (G.trans i j hi hj s) :=
  (G.transEquiv i j).naturality (le_inf hi hj) hWV s

/-- The glued comparisons satisfy the cocycle condition for all triples of charts over every open.
-/
theorem trans_trans (i j l : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hl : V ≤ U l)
    (s : (pushforwardVal (G.hom i) (G.sheaf i)).obj (op V)) :
    G.trans j l hj hl (G.trans i j hi hj s) = G.trans i l hi hl s :=
  TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (G.isSheaf_pushforwardVal l)
    (fun n : {n : G.κ // G.L n ≤ U i ⊓ U j ⊓ U l} ↦ V ⊓ G.L n.1) (fun _ ↦ inf_le_left)
    (TopCat.Sheaf.le_iSup_inf_of_le ((le_inf (le_inf hi hj) hl).trans
      ((G.isRefinedBy_inf_chartOpens i j).inf G.isRefinedBy_inf (G.isRefinedBy_chartOpen l))))
    fun n ↦ by
      have hVn : V ⊓ G.L n.1 ≤ V := inf_le_left
      have hnL : V ⊓ G.L n.1 ≤ G.L n.1 := inf_le_right
      have hni : G.L n.1 ≤ U i := n.2.trans (inf_le_left.trans inf_le_left)
      have hnj : G.L n.1 ≤ U j := n.2.trans (inf_le_left.trans inf_le_right)
      have hnl : G.L n.1 ≤ U l := n.2.trans inf_le_right
      refine Eq.trans (G.trans_map j l hj hl hVn _).symm
        (Eq.trans ?_ (G.trans_map i l hi hl hVn s))
      refine Eq.trans (congrArg (G.trans j l (hVn.trans hj) (hVn.trans hl))
        (Eq.trans (G.trans_map i j hi hj hVn s).symm
          (G.trans_app_of_le i j (hVn.trans hi) (hVn.trans hj) n.1 (le_inf hni hnj) hnL _))) ?_
      refine Eq.trans (G.trans_app_of_le j l (hVn.trans hj) (hVn.trans hl) n.1
        (le_inf hnj hnl) hnL _) ?_
      refine Eq.trans (G.loc_comp n.1 i j l hni hnj hnl (V ⊓ G.L n.1) hnL _) ?_
      exact (G.trans_app_of_le i l (hVn.trans hi) (hVn.trans hl) n.1 (le_inf hni hnl) hnL _).symm

/-! ### The glueing datum -/

/-- The glueing datum for the chart modules defined by comparisons over a refinement. -/
noncomputable def toChartGlueData : SchemeModuleGlue.ChartGlueData X U where
  chart := G.chart
  hom := G.hom
  sheaf := G.sheaf
  trans := G.trans
  trans_map := G.trans_map
  trans_trans := G.trans_trans

/-- The chart of `G.toChartGlueData` at `i` is `G.chart i`. -/
@[simp]
theorem toChartGlueData_chart (i : ι) : G.toChartGlueData.chart i = G.chart i := rfl

/-- The chart morphism of `G.toChartGlueData` at `i` is `G.hom i`. -/
@[simp]
theorem toChartGlueData_hom (i : ι) : G.toChartGlueData.hom i = G.hom i := rfl

/-- The chart module of `G.toChartGlueData` at `i` is `G.sheaf i`. -/
@[simp]
theorem toChartGlueData_sheaf (i : ι) : G.toChartGlueData.sheaf i = G.sheaf i := rfl

/-- The comparison map of `G.toChartGlueData` from chart `i` to chart `j` over `V` is `G.trans i j`.
-/
@[simp]
theorem toChartGlueData_trans (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j)
    (s : (pushforwardVal (G.hom i) (G.sheaf i)).obj (op V)) :
    G.toChartGlueData.trans i j hi hj s = G.trans i j hi hj s := rfl

end RefinementData

end DCAG.AlgebraicGeometry.ChartTransNonNested

end
