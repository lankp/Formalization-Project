/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/RestrictionCoverShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
import Preliminaries.ModulesOnSites.Sheaf.SectionwiseShortExact

/-!
# The Mayer-Vietoris sequence of an injective sheaf of modules

Let $X = U \cup V$ be an open covering and $\mathcal I$ an injective $\mathcal O$-module.  Write
$j_U$ for the inclusion of $U$.  Then

$$0 \to \mathcal I \to j_{U*} \mathcal I|_U \oplus j_{V*} \mathcal I|_V \to j_{U \cap V*} \mathcal
I|_{U \cap V} \to 0$$

is exact.

## Main definitions

* `DCAG.Cohomology.RestrictionCover.restrictPush`: the functor $j_{U*} j_U^*$.
* `DCAG.Cohomology.RestrictionCover.restrictPushTransition`: the map $j_{U*} j_U^* \to j_{T*} j_T^*$
  for $T \subseteq U$.
* `DCAG.Cohomology.RestrictionCover.restrictionCoverShortComplex`: the sequence for a complex of
  $\mathcal O$-modules.

## Main results

* `DCAG.Cohomology.RestrictionCover.restrictionCoverShortExact_object`: exactness for an injective
  $\mathcal O$-module.
* `DCAG.Cohomology.RestrictionCover.restrictionCoverShortExact`: exactness for a complex of
  injective $\mathcal O$-modules.

## References

* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
* [Stacks Project, Tag 08BV](https://stacks.math.columbia.edu/tag/08BV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Topology (openSubspace)
open ExtensionByZeroModules

universe u

namespace DCAG.Cohomology.RestrictionCover

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The functor $j_{U*} j_U^*$: the sections of $j_{U*} j_U^* \mathcal M$ over $W$ are $\mathcal M(W
\cap U)$.  It is an abbreviation, so that the lemmas on the two factors apply. -/
abbrev restrictPush (U : Opens X) :
    SheafOfModules.{u} O ⥤ SheafOfModules.{u} O :=
  jStar U O ⋙ jPush U O

/-- The functor $j_{U*} j_U^*$ is additive. -/
instance restrictPush_additive (U : Opens X) :
    (restrictPush O U).Additive := by
  have : (jStar U O).IsRightAdjoint := (jShriekAdjunction U O).isRightAdjoint
  have : (jPush U O).IsRightAdjoint := (jStarAdjunction U O).isRightAdjoint
  have : (jStar U O).Additive := Functor.additive_of_preserves_binary_products _
  have : (jPush U O).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

/-- The functor $W \mapsto W \cap U$ on the open subsets.  It is an abbreviation, so that the lemmas
on the two factors apply. -/
abbrev openIntersection (U : Opens X) : Opens X ⥤ Opens X :=
  Opens.map U.inclusion' ⋙ TopCat.Presheaf.imF U

/-- The restriction maps $\mathcal O(W) \to \mathcal O(W \cap U)$, as a morphism of sheaves of
rings. -/
def openIntersectionRingMap (U : Opens X) :
  O ⟶ ((openIntersection U).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).obj O :=
  toPushRing U O ≫
    ((Opens.map U.inclusion').sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (openSubspace U))).map (𝟙 (resRing U O))

/-- The functor $j_{U*} j_U^*$ is the direct image along $W \mapsto W \cap U$. -/
def restrictPushOpenIntersectionIso (U : Opens X) :
    restrictPush O U ≅ SheafOfModules.pushforward (openIntersectionRingMap O U) := by
  dsimp [restrictPush, jStar, jPush, openIntersectionRingMap, openIntersection]
  exact SheafOfModules.pushforwardComp (toPushRing U O) (𝟙 (resRing U O))

/-- The inclusions $W \cap T \subseteq W \cap U$ for $T \subseteq U$, as a natural transformation.
-/
def openIntersectionToOpenIntersection
    (T U : Opens X) (hTU : T ≤ U) :
    openIntersection T ⟶ openIntersection U where
  app W := homOfLE (by
    change T.isOpenEmbedding.functor.obj ((Opens.map T.inclusion').obj W) ≤
      U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj W)
    rw [Opens.functor_map_eq_inf, Opens.functor_map_eq_inf]
    exact inf_le_inf_left _ hTU)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The map $j_{U*} j_U^* \to j_{T*} j_T^*$ for $T \subseteq U$. -/
def restrictPushTransition (T U : Opens X) (hTU : T ≤ U) :
    restrictPush O U ⟶ restrictPush O T := by
  let α := openIntersectionToOpenIntersection T U hTU
  let q := SheafOfModules.pushforwardNatTrans
    (openIntersectionRingMap O U) α
  let e := restrictPushOpenIntersectionIso O U
  let eT := restrictPushOpenIntersectionIso O T
  exact e.hom ≫ q ≫ (SheafOfModules.pushforwardCongr (by
    ext W : 3
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    let cU := U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop
    let cT := T.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop
    have hc : α.app W.unop ≫ cU = cT := Subsingleton.elim _ _
    change ((O.obj.map cU.op ≫ O.obj.map (α.app W.unop).op).hom) x =
      (O.obj.map cT.op).hom x
    rw [← Functor.map_comp, ← op_comp, hc])).hom ≫ eT.inv

/-- On sections over $W$, the map $j_{U*} j_U^* \to j_{T*} j_T^*$ is the restriction from $W \cap U$
to $W \cap T$. -/
lemma restrictPushTransition_app_val_app
    (T U : Opens X) (hTU : T ≤ U) (M : SheafOfModules.{u} O)
    (W : (Opens X)ᵒᵖ) (x : ((restrictPush O U).obj M).val.obj W) :
    (((restrictPushTransition O T U hTU).app M).val.app W) x =
      (M.val.map ((openIntersectionToOpenIntersection T U hTU).app W.unop).op).hom x :=
  rfl

/-- On sections over $W$, the map $\mathcal M \to j_{U*} j_U^* \mathcal M$ is the restriction to $W
\cap U$. -/
lemma jStarAdjunction_unit_app_val_app
    (U : Opens X) (M : SheafOfModules.{u} O) (W : (Opens X)ᵒᵖ)
    (x : M.val.obj W) :
    (((jStarAdjunction U O).unit.app M).val.app W) x =
      M.val.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op x :=
  rfl

/-- The composite $\mathcal M \to j_{U*} j_U^* \mathcal M \to j_{T*} j_T^* \mathcal M$ is the
canonical map. -/
lemma restrictPushTransition_unit (T U : Opens X) (hTU : T ≤ U) :
    (jStarAdjunction U O).unit ≫ restrictPushTransition O T U hTU =
  (jStarAdjunction T O).unit := by
  ext M W x
  change (((jStarAdjunction U O).unit.app M).val.app W ≫
      ((restrictPushTransition O T U hTU).app M).val.app W) x =
    (((jStarAdjunction T O).unit.app M).val.app W) x
  rw [ModuleCat.comp_apply, restrictPushTransition_app_val_app]
  let cU := U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop
  let cT := T.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop
  let α := openIntersectionToOpenIntersection T U hTU
  have hc : α.app W.unop ≫ cU = cT := Subsingleton.elim _ _
  rw [jStarAdjunction_unit_app_val_app, jStarAdjunction_unit_app_val_app,
    ← M.val.map_comp_apply cU.op (α.app W.unop).op x, ← op_comp, hc]

/-- The functor $j_{U*} j_U^* \oplus j_{V*} j_V^*$. -/
def restrictionCoverMiddle (U V : Opens X) :
    SheafOfModules.{u} O ⥤ SheafOfModules.{u} O where
  obj M := (restrictPush O U).obj M ⊞ (restrictPush O V).obj M
  map f := biprod.map ((restrictPush O U).map f) ((restrictPush O V).map f)
  map_id M := by
    apply biprod.hom_ext <;> simp
  map_comp f g := by
    apply biprod.hom_ext <;> simp [Functor.map_comp]

/-- The functor $j_{U*} j_U^* \oplus j_{V*} j_V^*$ is additive. -/
instance restrictionCoverMiddle_additive (U V : Opens X) :
    (restrictionCoverMiddle O U V).Additive where
  map_add {A B f g} := by
    change biprod.map ((restrictPush O U).map (f + g)) ((restrictPush O V).map (f + g)) =
      biprod.map ((restrictPush O U).map f) ((restrictPush O V).map f) +
        biprod.map ((restrictPush O U).map g) ((restrictPush O V).map g)
    rw [Functor.map_add, Functor.map_add]
    apply biprod.hom_ext <;> simp [Preadditive.comp_add]

/-- The map $\mathcal M \to j_{U*} \mathcal M|_U \oplus j_{V*} \mathcal M|_V$. -/
def restrictionCoverFirst (U V : Opens X) :
    (CategoryTheory.Functor.id (SheafOfModules.{u} O)) ⟶
      restrictionCoverMiddle O U V where
  app M := biprod.lift ((jStarAdjunction U O).unit.app M)
    ((jStarAdjunction V O).unit.app M)
  naturality := by
    intro A B f
    apply biprod.hom_ext
    · simp [restrictionCoverMiddle, Category.assoc]
    · simp [restrictionCoverMiddle, Category.assoc]

/-- The map $j_{U*} \mathcal M|_U \oplus j_{V*} \mathcal M|_V \to j_{U \cap V*} \mathcal M|_{U \cap
V}$, the difference of the two restrictions. -/
def restrictionCoverSecond (U V : Opens X) :
    restrictionCoverMiddle O U V ⟶ restrictPush O (U ⊓ V) where
  app M := biprod.desc ((restrictPushTransition O (U ⊓ V) U inf_le_left).app M)
    (-((restrictPushTransition O (U ⊓ V) V inf_le_right).app M))
  naturality := by
    intro A B f
    apply biprod.hom_ext'
    · simpa [restrictionCoverMiddle, Category.assoc] using
        (restrictPushTransition O (U ⊓ V) U inf_le_left).naturality f
    · simpa [restrictionCoverMiddle, Category.assoc,
        Preadditive.neg_comp, Preadditive.comp_neg] using
        congrArg Neg.neg
          ((restrictPushTransition O (U ⊓ V) V inf_le_right).naturality f)

/-- The composite of the two maps is zero. -/
lemma restrictionCoverFirst_comp_second (U V : Opens X) :
    restrictionCoverFirst O U V ≫ restrictionCoverSecond O U V = 0 := by
  apply NatTrans.ext
  funext M
  change biprod.lift ((jStarAdjunction U O).unit.app M)
      ((jStarAdjunction V O).unit.app M) ≫
      biprod.desc ((restrictPushTransition O (U ⊓ V) U inf_le_left).app M)
        (-((restrictPushTransition O (U ⊓ V) V inf_le_right).app M)) = 0
  rw [biprod.lift_desc]
  have hU : (jStarAdjunction U O).unit.app M ≫
      (restrictPushTransition O (U ⊓ V) U inf_le_left).app M =
      (jStarAdjunction (U ⊓ V) O).unit.app M :=
    NatTrans.congr_app (restrictPushTransition_unit O (U ⊓ V) U inf_le_left) M
  have hV : (jStarAdjunction V O).unit.app M ≫
      (restrictPushTransition O (U ⊓ V) V inf_le_right).app M =
      (jStarAdjunction (U ⊓ V) O).unit.app M :=
    NatTrans.congr_app (restrictPushTransition_unit O (U ⊓ V) V inf_le_right) M
  rw [Preadditive.comp_neg, hU, hV, add_neg_cancel]

/-- Sections of a sheaf of sets over $A$ and $B$ which agree on $A \cap B$ come from a section over
$A \cup B$. -/
lemma sheafSections_glue (F : TopCat.Presheaf (Type u) X)
    (hF : F.IsSheaf) (A B : Opens X) (xA : F.obj (op A))
    (xB : F.obj (op B))
    (hAB : F.map (homOfLE inf_le_left).op xA =
      F.map (homOfLE inf_le_right).op xB) :
    ∃ x : F.obj (op (A ⊔ B)),
      F.map (homOfLE le_sup_left).op x = xA ∧
      F.map (homOfLE le_sup_right).op x = xB := by
  have hs := (Opens.mayerVietorisSquare A B).sheafCondition_of_sheaf ⟨F, hF⟩
  exact ⟨hs.glue xA xB hAB, hs.map_f₂₄_op_glue xA xB hAB, hs.map_f₃₄_op_glue xA xB hAB⟩

/-- Sections of a sheaf of sets over $A$ and $B$ which agree on $A \cap B$ come from a section over
$W$, if $W = A \cup B$. -/
lemma sheafSections_glue_cover (F : TopCat.Presheaf (Type u) X)
    (hF : F.IsSheaf) (A B W : Opens X) (hcover : A ⊔ B = W)
    (xA : F.obj (op A)) (xB : F.obj (op B))
    (hAB : F.map (homOfLE inf_le_left).op xA =
      F.map (homOfLE inf_le_right).op xB) :
    ∃ x : F.obj (op W),
      F.map (homOfLE (le_sup_left.trans (le_of_eq hcover))).op x = xA ∧
      F.map (homOfLE (le_sup_right.trans (le_of_eq hcover))).op x = xB := by
  obtain ⟨x, hxA, hxB⟩ := sheafSections_glue F hF A B xA xB hAB
  subst W
  exact ⟨x, by simpa using hxA, by simpa using hxB⟩

/-- Two sections over $W = A \cup B$ which agree on $A$ and on $B$ are equal. -/
lemma sheafSections_ext_cover (F : TopCat.Presheaf (Type u) X)
    (hF : F.IsSheaf) (A B W : Opens X) (hcover : A ⊔ B = W)
    (x y : F.obj (op W))
    (hA : F.map (homOfLE (le_sup_left.trans (le_of_eq hcover))).op x =
      F.map (homOfLE (le_sup_left.trans (le_of_eq hcover))).op y)
    (hB : F.map (homOfLE (le_sup_right.trans (le_of_eq hcover))).op x =
      F.map (homOfLE (le_sup_right.trans (le_of_eq hcover))).op y) : x = y := by
  subst W
  exact ((Opens.mayerVietorisSquare A B).sheafCondition_of_sheaf ⟨F, hF⟩).ext hA hB

/-- If $X = U \cup V$, then $W = (W \cap U) \cup (W \cap V)$. -/
lemma openIntersection_cover (U V W : Opens X) (hUV : U ⊔ V = ⊤) :
    (openIntersection U).obj W ⊔ (openIntersection V).obj W = W := by
  simp [openIntersection, ← inf_sup_left, hUV]

/-- The sequence for a complex of $\mathcal O$-modules. -/
def restrictionCoverShortComplex (U V : Opens X)
    (K : CochainComplex (SheafOfModules.{u} O) ℤ) :
    ShortComplex (CochainComplex (SheafOfModules.{u} O) ℤ) := by
  let c := ComplexShape.up ℤ
  let F₂ := restrictionCoverMiddle O U V
  let F₃ := restrictPush O (U ⊓ V)
  let : F₃.Additive := by infer_instance
  refine {
    X₁ := K
    X₂ := (F₂.mapHomologicalComplex c).obj K
    X₃ := (F₃.mapHomologicalComplex c).obj K
    f := (NatTrans.mapHomologicalComplex (restrictionCoverFirst O U V) c).app K
    g := (NatTrans.mapHomologicalComplex (restrictionCoverSecond O U V) c).app K
    zero := ?_ }
  rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp,
    restrictionCoverFirst_comp_second]
  ext n
  simp [F₃]

variable {O}

/-- A sequence $\mathcal M_1 \to \mathcal M_2 \to \mathcal M_3$ of $\mathcal O$-modules which is
short exact on the sections over every open subset is short exact. -/
private theorem shortExact_of_sectionwise (S : ShortComplex (SheafOfModules.{u} O))
    (hf : ∀ W, Function.Injective (S.f.val.app W))
    (hfg : ∀ W, Function.Exact (S.f.val.app W) (S.g.val.app W))
    (hg : ∀ W, Function.Surjective (S.g.val.app W)) : S.ShortExact :=
  ShortExact.reflects_shortExact_of_faithful (SheafOfModules.forget O)
    { exact := PresheafOfModules.exact_of_sectionwise _ hfg
      mono_f := PresheafOfModules.mono_of_injective hf
      epi_g := PresheafOfModules.epi_of_surjective hg }

/-- The presheaf of the sets of sections of an $\mathcal O$-module is a sheaf. -/
private theorem isSheaf_sections (M : SheafOfModules.{u} O) :
    TopCat.Presheaf.IsSheaf (((SheafOfModules.toSheaf O).obj M).obj ⋙ forget AddCommGrpCat) :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mp
    ((SheafOfModules.toSheaf O).obj M).property

/-- On sections over $W$, the map $\mathcal M \to j_{U*} j_U^* \mathcal M$ is the restriction to $W
\cap U$. -/
private theorem jStarAdjunction_unit_app_val_app_eq (U : Opens X) (M : SheafOfModules.{u} O)
    (W : Opens X) (h : (openIntersection U).obj W ≤ W) (x : M.val.obj (op W)) :
    (((jStarAdjunction U O).unit.app M).val.app (op W)) x = M.val.map (homOfLE h).op x :=
  jStarAdjunction_unit_app_val_app O U M (op W) x

/-- Two sections of $\mathcal M \oplus \mathcal N$ with the same components are equal. -/
private theorem biprod_section_ext {M N : SheafOfModules.{u} O} {W : (Opens X)ᵒᵖ}
    {x y : (M ⊞ N).val.obj W} (h₁ : (biprod.fst : M ⊞ N ⟶ M).val.app W x =
      (biprod.fst : M ⊞ N ⟶ M).val.app W y)
    (h₂ : (biprod.snd : M ⊞ N ⟶ N).val.app W x =
      (biprod.snd : M ⊞ N ⟶ N).val.app W y) : x = y := by
  have h (z : (M ⊞ N).val.obj W) : (biprod.inl : M ⟶ M ⊞ N).val.app W
      ((biprod.fst : M ⊞ N ⟶ M).val.app W z) +
      (biprod.inr : N ⟶ M ⊞ N).val.app W ((biprod.snd : M ⊞ N ⟶ N).val.app W z) = z :=
    congrArg (fun f : M ⊞ N ⟶ M ⊞ N ↦ f.val.app W z) biprod.total
  rw [← h x, ← h y, h₁, h₂]

variable {U V : Opens X} {M : SheafOfModules.{u} O} {W : Opens X}

/-- The value of the second map at a section with the components $a$ and $b$ is $a|_{U \cap V} -
b|_{U \cap V}$. -/
private theorem restrictionCoverSecond_val_app
    (x : ((restrictionCoverMiddle O U V).obj M).val.obj (op W)) :
    ((restrictionCoverSecond O U V).app M).val.app (op W) x =
      ((restrictPushTransition O (U ⊓ V) U inf_le_left).app M).val.app (op W)
        ((biprod.fst : (restrictPush O U).obj M ⊞ (restrictPush O V).obj M ⟶ _).val.app (op W) x) -
      ((restrictPushTransition O (U ⊓ V) V inf_le_right).app M).val.app (op W)
        ((biprod.snd : (restrictPush O U).obj M ⊞ (restrictPush O V).obj M ⟶ _).val.app
          (op W) x) := by
  have h := biprod.desc_eq (f := (restrictPushTransition O (U ⊓ V) U inf_le_left).app M)
    (g := -(restrictPushTransition O (U ⊓ V) V inf_le_right).app M)
  rw [Preadditive.comp_neg, ← sub_eq_add_neg] at h
  exact congrArg (fun f : (restrictPush O U).obj M ⊞ (restrictPush O V).obj M ⟶ _ ↦
    f.val.app (op W) x) h

/-- The component in $\mathcal M(W \cap U)$ of the image of a section $s$ of $\mathcal M$ is $s|_{W
\cap U}$. -/
private theorem fst_restrictionCoverFirst_val_app (s : M.val.obj (op W)) :
    (biprod.fst : (restrictPush O U).obj M ⊞ (restrictPush O V).obj M ⟶ _).val.app (op W)
      (((restrictionCoverFirst O U V).app M).val.app (op W) s) =
        ((jStarAdjunction U O).unit.app M).val.app (op W) s :=
  congrArg (fun f : M ⟶ (restrictPush O U).obj M ↦ f.val.app (op W) s) (biprod.lift_fst _ _)

/-- The component in $\mathcal M(W \cap V)$ of the image of a section $s$ of $\mathcal M$ is $s|_{W
\cap V}$. -/
private theorem snd_restrictionCoverFirst_val_app (s : M.val.obj (op W)) :
    (biprod.snd : (restrictPush O U).obj M ⊞ (restrictPush O V).obj M ⟶ _).val.app (op W)
      (((restrictionCoverFirst O U V).app M).val.app (op W) s) =
        ((jStarAdjunction V O).unit.app M).val.app (op W) s :=
  congrArg (fun f : M ⟶ (restrictPush O V).obj M ↦ f.val.app (op W) s) (biprod.lift_snd _ _)

/-- If $X = U \cup V$, then a section of $\mathcal M$ is determined by its restrictions to $U$ and
to $V$. -/
private theorem restrictionCoverFirst_val_app_injective (hUV : U ⊔ V = ⊤) :
    Function.Injective (((restrictionCoverFirst O U V).app M).val.app (op W)) := by
  intro x y h
  have hU := congrArg
    ((biprod.fst : (restrictPush O U).obj M ⊞ (restrictPush O V).obj M ⟶ _).val.app (op W)) h
  have hV := congrArg
    ((biprod.snd : (restrictPush O U).obj M ⊞ (restrictPush O V).obj M ⟶ _).val.app (op W)) h
  have hW := openIntersection_cover U V W hUV
  rw [fst_restrictionCoverFirst_val_app, fst_restrictionCoverFirst_val_app,
    jStarAdjunction_unit_app_val_app_eq U M W (le_sup_left.trans hW.le),
    jStarAdjunction_unit_app_val_app_eq U M W (le_sup_left.trans hW.le)] at hU
  rw [snd_restrictionCoverFirst_val_app, snd_restrictionCoverFirst_val_app,
    jStarAdjunction_unit_app_val_app_eq V M W (le_sup_right.trans hW.le),
    jStarAdjunction_unit_app_val_app_eq V M W (le_sup_right.trans hW.le)] at hV
  exact sheafSections_ext_cover _ (isSheaf_sections M) _ _ W hW x y hU hV

/-- If $X = U \cup V$, then sections of $\mathcal M$ over $W \cap U$ and $W \cap V$ which agree on
$W \cap U \cap V$ come from a section over $W$. -/
private theorem exists_unit_app_val_app_eq (hUV : U ⊔ V = ⊤)
    (a : ((restrictPush O U).obj M).val.obj (op W)) (b : ((restrictPush O V).obj M).val.obj (op W))
    (h : ((restrictPushTransition O (U ⊓ V) U inf_le_left).app M).val.app (op W) a =
      ((restrictPushTransition O (U ⊓ V) V inf_le_right).app M).val.app (op W) b) :
    ∃ s : M.val.obj (op W), ((jStarAdjunction U O).unit.app M).val.app (op W) s = a ∧
      ((jStarAdjunction V O).unit.app M).val.app (op W) s = b := by
  have hW := openIntersection_cover U V W hUV
  let F := ((SheafOfModules.toSheaf O).obj M).obj ⋙ forget AddCommGrpCat
  have hD : (openIntersection U).obj W ⊓ (openIntersection V).obj W ≤
      (openIntersection (U ⊓ V)).obj W := by
    simp [openIntersection, inf_assoc, inf_left_comm]
  rw [restrictPushTransition_app_val_app, restrictPushTransition_app_val_app] at h
  have h' : F.map (homOfLE inf_le_left).op a = F.map (homOfLE inf_le_right).op b := by
    have := congrArg (F.map (homOfLE hD).op) h
    exact ((ConcreteCategory.congr_hom (F.map_comp _ _) a).trans this).trans
      (ConcreteCategory.congr_hom (F.map_comp _ _) b).symm
  obtain ⟨s, hs, hs'⟩ := sheafSections_glue_cover F (isSheaf_sections M) _ _ W hW a b h'
  exact ⟨s, (jStarAdjunction_unit_app_val_app_eq U M W (le_sup_left.trans hW.le) s).trans hs,
    (jStarAdjunction_unit_app_val_app_eq V M W (le_sup_right.trans hW.le) s).trans hs'⟩

/-- If $\mathcal I$ is injective, then the second map is surjective on sections. -/
private theorem restrictionCoverSecond_val_app_surjective [Injective M] :
    Function.Surjective (((restrictionCoverSecond O U V).app M).val.app (op W)) := by
  intro z
  obtain ⟨y, hy⟩ := InjectiveRestriction.injective_restriction_surjective O M
    (((openIntersectionToOpenIntersection (U ⊓ V) U inf_le_left).app W).le) z
  refine ⟨(biprod.inl : _ ⟶ (restrictPush O U).obj M ⊞ (restrictPush O V).obj M).val.app (op W) y,
    (congrArg (fun f : (restrictPush O U).obj M ⟶ _ ↦ f.val.app (op W) y)
      (biprod.inl_desc _ _)).trans ?_⟩
  exact (restrictPushTransition_app_val_app O _ _ _ M (op W) y).trans hy

variable (O U V)

/-- If $X = U \cup V$ and $\mathcal I$ is an injective $\mathcal O$-module, then $0 \to \mathcal I
\to j_{U*} \mathcal I|_U \oplus j_{V*} \mathcal I|_V \to j_{U \cap V*} \mathcal I|_{U \cap V} \to 0$
is exact. -/
lemma restrictionCoverShortExact_object (hUV : U ⊔ V = ⊤) (M : SheafOfModules.{u} O) [Injective M] :
    (ShortComplex.mk ((restrictionCoverFirst O U V).app M)
      ((restrictionCoverSecond O U V).app M)
      (NatTrans.congr_app (restrictionCoverFirst_comp_second O U V) M)).ShortExact := by
  refine shortExact_of_sectionwise _ (fun W ↦ restrictionCoverFirst_val_app_injective hUV)
    (fun W x ↦ ⟨fun hx ↦ ?_, ?_⟩) (fun W ↦ restrictionCoverSecond_val_app_surjective)
  · obtain ⟨s, hs, hs'⟩ := exists_unit_app_val_app_eq hUV _ _
      (sub_eq_zero.1 ((restrictionCoverSecond_val_app x).symm.trans hx))
    exact ⟨s, biprod_section_ext ((fst_restrictionCoverFirst_val_app s).trans hs)
      ((snd_restrictionCoverFirst_val_app s).trans hs')⟩
  · rintro ⟨s, rfl⟩
    exact congrArg (fun f : M ⟶ (restrictPush O (U ⊓ V)).obj M ↦ f.val.app W s)
      (NatTrans.congr_app (restrictionCoverFirst_comp_second O U V) M)

/-- The sequence is exact for a complex of injective $\mathcal O$-modules, if $X = U \cup V$. -/
lemma restrictionCoverShortExact (hUV : U ⊔ V = ⊤)
    (K : CochainComplex (SheafOfModules.{u} O) ℤ)
    [∀ n, Injective (K.X n)] :
    (restrictionCoverShortComplex O U V K).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  exact fun n ↦ restrictionCoverShortExact_object O U V hUV (K.X n)

end DCAG.Cohomology.RestrictionCover
