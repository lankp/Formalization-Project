/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules; docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.SheavesOnSpaces.Stalk.Restrict
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.OpenSubspace

/-!
# Extension by zero of modules along an open immersion

Let $(X, \mathcal O)$ be a ringed space and $j : U \to X$ the inclusion of an open subset. The
restriction $j^*$ of modules has the left adjoint $j_!$, the extension by zero, and the right
adjoint $j_*$. The functor $j_!$ is fully faithful, and $j_! j^* G \to G$ is an isomorphism if the
stalks of $G$ outside $U$ are zero.

## Main definitions

* `ExtensionByZeroModules.jStar`, `ExtensionByZeroModules.jShriek`,
  `ExtensionByZeroModules.jPush`: the functors $j^*$, $j_!$ and $j_*$.
* `ExtensionByZeroModules.openImmersionTriple`: the adjunctions $j_! \dashv j^* \dashv j_*$.

## Main results

* `ExtensionByZeroModules.isIso_jShriekAdjunction_unit`: $F \to j^* j_! F$ is an isomorphism.
* `ExtensionByZeroModules.isZero_stalk_jShriek`: the stalks of $j_! F$ outside $U$ are zero.
* `ExtensionByZeroModules.isIso_of_stalk_isIso`: a homomorphism of $\mathcal O$-modules is an
  isomorphism if it is one on every stalk.
* `ExtensionByZeroModules.counit_isIso_of_stalk_isZero`: $j_! j^* G \to G$ is an isomorphism if
  $G_x = 0$ for $x \notin U$.

## Implementation notes

Modules are Mathlib's `SheafOfModules` on the site `Opens X`, and $j^*$ is the pushforward along
the functor `Opens U ⥤ Opens X`, which maps an open subset of $U$ to its image.

## References

* [Stacks Project, Tag 00AB](https://stacks.math.columbia.edu/tag/00AB)
-/

@[expose] public section

open CategoryTheory DCAG.Topology TopologicalSpace Opposite Limits

universe u

namespace ExtensionByZeroModules

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

variable {X : TopCat.{u}} (U : Opens X)

/-- The functor `Opens U ⥤ Opens X` is continuous. -/
instance imF_isContinuous : (TopCat.Presheaf.imF U).IsContinuous
    (Opens.grothendieckTopology (openSubspace U)) (Opens.grothendieckTopology X) :=
  U.isOpenEmbedding.functor_isContinuous

variable (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The restriction $\mathcal O|_U$ of the sheaf of rings $\mathcal O$. It is an `abbrev` so that
the lemmas on the pushforward of sheaves apply. -/
noncomputable abbrev resRing : Sheaf (Opens.grothendieckTopology (openSubspace U)) RingCat.{u} :=
  ((TopCat.Presheaf.imF U).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology (openSubspace U)) (Opens.grothendieckTopology X)).obj O

/-- The restriction of presheaves of modules has a left adjoint. -/
instance presheafPushforwardIsRightAdjoint :
    (PresheafOfModules.pushforward.{u} (F := TopCat.Presheaf.imF U) (R := O.obj)
      (S := (resRing U O).obj)
      (𝟙 (resRing U O) : resRing U O ⟶ resRing U O).hom).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward _

/-- The restriction of sheaves of modules has a left adjoint. -/
@[sga "4 IV 11.3.1" "special case"]
instance sheafPushforwardIsRightAdjoint :
    (SheafOfModules.pushforward.{u} (F := TopCat.Presheaf.imF U) (R := O) (S := resRing U O)
      (𝟙 (resRing U O) : resRing U O ⟶ resRing U O)).IsRightAdjoint := by
  have := presheafPushforwardIsRightAdjoint U O
  exact SheafOfModules.instIsRightAdjointPushforward _

/-- The restriction $j^*$ of $\mathcal O$-modules to $U$. -/
noncomputable def jStar : SheafOfModules.{u} O ⥤ SheafOfModules.{u} (resRing U O) :=
  SheafOfModules.pushforward (𝟙 (resRing U O))

/-- The extension by zero $j_!$, the left adjoint of $j^*$. -/
noncomputable def jShriek : SheafOfModules.{u} (resRing U O) ⥤ SheafOfModules.{u} O :=
  SheafOfModules.pullback (𝟙 (resRing U O))

/-- The adjunction $j_! \dashv j^*$. -/
@[stacks 00A7 "(2)"]
noncomputable def jShriekAdjunction : jShriek U O ⊣ jStar U O :=
  SheafOfModules.pullbackPushforwardAdjunction (𝟙 (resRing U O))

/-- The homomorphism $\mathcal O \to j_*(\mathcal O|_U)$, which restricts a section over $V$ to
$V \cap U$. -/
noncomputable def toPushRing :
    O ⟶ ((Opens.map U.inclusion').sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology (openSubspace U))).obj
      (resRing U O) :=
  ⟨Functor.whiskerRight (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) O.obj⟩

/-- The direct image $j_*$ of $\mathcal O|_U$-modules. -/
noncomputable def jPush : SheafOfModules.{u} (resRing U O) ⥤ SheafOfModules.{u} O :=
  SheafOfModules.pushforward (toPushRing U O)

/-- The restriction $\mathcal O(V) \to \mathcal O(j(j^{-1}(V)))$ is `toPushRing`. -/
theorem toPushRing_left :
    Functor.whiskerRight (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) O.obj =
      (toPushRing U O).hom ≫ (Opens.map U.inclusion').op.whiskerLeft
        (𝟙 (resRing U O) : resRing U O ⟶ resRing U O).hom :=
  rfl

/-- For an open subset $W$ of $U$ the composite
$\mathcal O(j(W)) \to \mathcal O(j(j^{-1}(j(W)))) \to \mathcal O(j(W))$ is the identity. -/
theorem map_counit_comp_map_unit (W : (Opens (openSubspace U))ᵒᵖ) :
    O.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app
          ((TopCat.Presheaf.imF U).obj W.unop)).op ≫
        O.obj.map ((TopCat.Presheaf.imF U).map
          (U.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop)).op =
      𝟙 (O.obj.obj (op ((TopCat.Presheaf.imF U).obj W.unop))) := by
  rw [← Functor.map_comp, ← op_comp,
    show ((TopCat.Presheaf.imF U).map (U.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop) ≫
          U.isOpenEmbedding.isOpenMap.adjunction.counit.app
            ((TopCat.Presheaf.imF U).obj W.unop)) = 𝟙 _ from
      Subsingleton.elim _ _, op_id]
  simp

/-- The composite $\mathcal O|_U \to j^{-1} j_* (\mathcal O|_U) \to \mathcal O|_U$ is the
identity. -/
theorem toPushRing_right :
    (𝟙 (resRing U O) : resRing U O ⟶ resRing U O).hom ≫
        (TopCat.Presheaf.imF U).op.whiskerLeft (toPushRing U O).hom ≫
        Functor.whiskerRight (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.unit)
          (resRing U O).obj = 𝟙 (resRing U O).obj := by
  ext W : 2
  exact map_counit_comp_map_unit U O W

/-- The adjunction $j^* \dashv j_*$. -/
noncomputable def jStarAdjunction : jStar U O ⊣ jPush U O :=
  SheafOfModules.pushforwardPushforwardAdj U.isOpenEmbedding.isOpenMap.adjunction _ _
    (toPushRing_left U O) (toPushRing_right U O)

/-- For an open subset $W$ of $U$, $W \to j^{-1}(j(W))$ is an isomorphism. -/
instance isIso_adjunction_unit : IsIso U.isOpenEmbedding.isOpenMap.adjunction.unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  exact ⟨homOfLE (le_of_eq (Opens.map_functor_eq W)), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- The isomorphism $j^* j_* \cong \mathrm{id}$. -/
noncomputable def jStarPushIso :
    jPush U O ⋙ jStar U O ≅ 𝟭 (SheafOfModules.{u} (resRing U O)) :=
  SheafOfModules.pushforwardComp (𝟙 (resRing U O)) (toPushRing U O) ≪≫
    SheafOfModules.pushforwardNatIso _ (asIso U.isOpenEmbedding.isOpenMap.adjunction.unit) ≪≫
    SheafOfModules.pushforwardCongr (by ext W : 3; exact map_counit_comp_map_unit U O W) ≪≫
    SheafOfModules.pushforwardId _

/-- The counit $j^* j_* F \to F$ is an isomorphism. -/
instance isIso_jStarAdjunction_counit : IsIso (jStarAdjunction U O).counit :=
  (jStarAdjunction U O).isIso_counit_of_iso (jStarPushIso U O)

/-- The adjunctions $j_! \dashv j^* \dashv j_*$. -/
noncomputable def openImmersionTriple :
    Adjunction.Triple (jShriek U O) (jStar U O) (jPush U O) :=
  ⟨jShriekAdjunction U O, jStarAdjunction U O⟩

/-- The unit $F \to j^* j_! F$ is an isomorphism. -/
theorem isIso_jShriekAdjunction_unit : IsIso (jShriekAdjunction U O).unit :=
  (openImmersionTriple U O).isIso_unit_iff_isIso_counit.2 (isIso_jStarAdjunction_counit U O)

/-! ### The extension by zero of presheaves outside $U$ -/

/-- The restriction of presheaves of modules to $U$. It is an `abbrev` so that the lemmas on the
pushforward of presheaves apply. -/
noncomputable abbrev jpStar :
    PresheafOfModules.{u} O.obj ⥤ PresheafOfModules.{u} (resRing U O).obj :=
  PresheafOfModules.pushforward (𝟙 (resRing U O) : resRing U O ⟶ resRing U O).hom

/-- The left adjoint $j_{p!}$ of the restriction of presheaves of modules. It is an `abbrev` so
that the lemmas on the pullback of presheaves apply. -/
noncomputable abbrev jpShriek :
    PresheafOfModules.{u} (resRing U O).obj ⥤ PresheafOfModules.{u} O.obj :=
  PresheafOfModules.pullback (𝟙 (resRing U O) : resRing U O ⟶ resRing U O).hom

/-- The presheaf $j_{p!} M$ corepresents $N \mapsto \mathrm{Hom}(M, N|_U)$. -/
noncomputable def jpShriekCorepresentableBy (M : PresheafOfModules.{u} (resRing U O).obj) :
    (jpStar U O ⋙ coyoneda.obj (op M)).CorepresentableBy ((jpShriek U O).obj M) where
  homEquiv {N} := (PresheafOfModules.pullbackPushforwardAdjunction _).homEquiv M N
  homEquiv_comp _ _ :=
    (PresheafOfModules.pullbackPushforwardAdjunction _).homEquiv_naturality_right _ _

/-- For an open subset $W$ of $U$, $j_{p!}$ takes the free presheaf of modules on $W$ to the free
presheaf of modules on $j(W)$. -/
noncomputable def jpShriekFreeYonedaIso (W : Opens (openSubspace U)) :
    (jpShriek U O).obj ((PresheafOfModules.free (resRing U O).obj).obj (yoneda.obj W)) ≅
      (PresheafOfModules.free O.obj).obj (yoneda.obj ((TopCat.Presheaf.imF U).obj W)) :=
  (jpShriekCorepresentableBy U O _).uniqueUpToIso
    (PresheafOfModules.pushforwardCompCoyonedaFreeYonedaCorepresentableBy _ W)

/-- The image in $X$ of an open subset of $U$ is contained in $U$. -/
theorem imF_le (W : Opens (openSubspace U)) : (TopCat.Presheaf.imF U).obj W ≤ U := by
  rintro x ⟨y, _, rfl⟩
  exact y.2

/-- An open subset of $X$ that is not contained in $U$ is not contained in the image of an open
subset of $U$. -/
private theorem not_le_imF {V : Opens X} (hV : ¬ V ≤ U) (W : Opens (openSubspace U)) :
    ¬ V ≤ (TopCat.Presheaf.imF U).obj W :=
  fun h ↦ hV (h.trans (imF_le U W))

/-- The free presheaf of modules on $V'$ is zero on an open subset $V \not\subseteq V'$. -/
private theorem isZero_free_yoneda_obj {V V' : Opens X} (h : ¬ V ≤ V') :
    IsZero (((PresheafOfModules.free O.obj).obj (yoneda.obj V')).obj (op V)) := by
  have : Subsingleton (((PresheafOfModules.free O.obj).obj (yoneda.obj V')).obj (op V)) :=
    ⟨fun _ _ ↦ Finsupp.ext fun f ↦ (h (leOfHom f)).elim⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The presheaf $j_{p!}$ of a free presheaf of modules on an open subset of $U$ is zero on
$V \not\subseteq U$. -/
private theorem isZero_jpShriek_freeYoneda_obj (W : Opens (openSubspace U)) {V : Opens X}
    (hV : ¬ V ≤ U) :
    IsZero (((jpShriek U O).obj
      ((PresheafOfModules.free (resRing U O).obj).obj (yoneda.obj W))).obj (op V)) :=
  (isZero_free_yoneda_obj O (not_le_imF U hV W)).of_iso
    ((PresheafOfModules.evaluation O.obj (op V)).mapIso (jpShriekFreeYonedaIso U O W))

/-- The functor $j_{p!}$ preserves colimits. -/
instance jpShriek_preservesColimitsOfSize :
    Limits.PreservesColimitsOfSize.{u, u} (jpShriek U O) :=
  (PresheafOfModules.pullbackPushforwardAdjunction _).leftAdjoint_preservesColimits

/-- The functor $j_{p!}$ preserves colimits over categories of the lowest universe. -/
instance jpShriek_preservesColimitsOfSizeZero :
    Limits.PreservesColimitsOfSize.{0, 0} (jpShriek U O) :=
  (PresheafOfModules.pullbackPushforwardAdjunction _).leftAdjoint_preservesColimits

/-- If $j_{p!}$ is zero on $V$ for the objects of a diagram, then also for its colimit. -/
private theorem isZero_jpShriek_pt_of_isColimit {J : Type*} [Category J] {F : J ⥤ _}
    {c : Cocone F} {V : Opens X}
    [PreservesColimit F (jpShriek U O ⋙ PresheafOfModules.evaluation O.obj (op V))]
    (hc : IsColimit c)
    (h : ∀ j, IsZero (((jpShriek U O).obj (F.obj j)).obj (op V))) :
    IsZero (((jpShriek U O).obj c.pt).obj (op V)) :=
  IsColimit.isZero_pt (isColimitOfPreserves (jpShriek U O ⋙ PresheafOfModules.evaluation O.obj
    (op V)) hc) (Functor.isZero _ h)

/-- The presheaf $j_{p!}$ of a coproduct of free presheaves of modules on open subsets of $U$ is
zero on $V \not\subseteq U$. -/
private theorem isZero_jpShriek_freeYonedaCoproduct (N : PresheafOfModules.{u} (resRing U O).obj)
    {V : Opens X} (hV : ¬ V ≤ U) :
    IsZero (((jpShriek U O).obj N.freeYonedaCoproduct).obj (op V)) :=
  isZero_jpShriek_pt_of_isColimit U O (colimit.isColimit _) fun m ↦
    isZero_jpShriek_freeYoneda_obj U O m.as.1.unop hV

/-- The presheaf $j_{p!} M$ is zero on an open subset $V \not\subseteq U$. -/
theorem isZero_jpShriek_obj (M : PresheafOfModules.{u} (resRing U O).obj)
    {V : Opens X} (hV : ¬ V ≤ U) : IsZero (((jpShriek U O).obj M).obj (op V)) :=
  isZero_jpShriek_pt_of_isColimit U O M.isColimitFreeYonedaCoproductsCokernelCofork fun j ↦ by
    cases j <;> exact isZero_jpShriek_freeYonedaCoproduct U O _ hV

/-- The presheaf of abelian groups of $j_{p!} M$ is zero on an open subset $V \not\subseteq U$. -/
private theorem isZero_jpShriek_presheaf_obj (M : PresheafOfModules.{u} (resRing U O).obj)
    {V : Opens X} (hV : ¬ V ≤ U) : IsZero (((jpShriek U O).obj M).presheaf.obj (op V)) :=
  @AddCommGrpCat.isZero_of_subsingleton _
    (ModuleCat.isZero_iff_subsingleton.1 (isZero_jpShriek_obj U O M hV))

/-- The stalk of $j_{p!} M$ at a point outside $U$ is zero. -/
private theorem isZero_stalk_jpShriek (M : PresheafOfModules.{u} (resRing U O).obj) (x : X)
    (hx : x ∉ U) :
    IsZero (TopCat.Presheaf.stalk (X := X) ((jpShriek U O).obj M).presheaf x) := by
  refine Limits.IsColimit.isZero_pt (Limits.colimit.isColimit _) (Functor.isZero _ fun V ↦ ?_)
  exact isZero_jpShriek_presheaf_obj U O M fun hle ↦ hx (hle V.unop.2)

/-- The sheaf of abelian groups of $j_! F$ is the sheafification of the presheaf of abelian groups
of $j_{p!} F$. -/
noncomputable def jShriekPresheafIso (F : SheafOfModules.{u} (resRing U O)) :
    ((jShriek U O).obj F).val.presheaf ≅
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          ((jpShriek U O).obj F.val).presheaf) :=
  (SheafOfModules.forget O ⋙ PresheafOfModules.toPresheaf O.obj).mapIso
      ((SheafOfModules.pullbackIso (𝟙 (resRing U O))).app F) ≪≫
    (PresheafOfModules.sheafificationCompForgetCompToPresheaf (𝟙 O.obj)).app _

/-- The stalk of $j_! F$ at a point outside $U$ is zero ([Stacks Project, Tag
00AB](https://stacks.math.columbia.edu/tag/00AB)). -/
theorem isZero_stalk_jShriek (F : SheafOfModules.{u} (resRing U O)) (x : X) (hx : x ∉ U) :
    IsZero (TopCat.Presheaf.stalk (X := X) ((jShriek U O).obj F).val.presheaf x) := by
  have hiso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (toSheafify (Opens.grothendieckTopology X) ((jpShriek U O).obj F.val).presheaf)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} _
  exact ((isZero_stalk_jpShriek U O F.val x hx).of_iso
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (toSheafify (Opens.grothendieckTopology X)
        ((jpShriek U O).obj F.val).presheaf))).symm).of_iso
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso (jShriekPresheafIso U O F))

/-! ### Isomorphisms on stalks -/

/-- The presheaf of abelian groups of an $\mathcal O$-module. It is an `abbrev` so that the lemmas
on the composite of the two functors apply. -/
noncomputable abbrev toAb : SheafOfModules.{u} O ⥤ TopCat.Presheaf AddCommGrpCat.{u} X :=
  SheafOfModules.forget O ⋙ PresheafOfModules.toPresheaf O.obj

/-- A homomorphism of $\mathcal O$-modules is an isomorphism if it is one on every stalk. -/
theorem isIso_of_stalk_isIso {M N : SheafOfModules.{u} O} (f : M ⟶ N)
    (h : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((toAb O).map f))) : IsIso f := by
  have h' : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((SheafOfModules.toSheaf O).map f).hom) := h
  have : IsIso ((SheafOfModules.toSheaf O).map f) :=
    TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ((SheafOfModules.toSheaf O).map f)
  exact isIso_of_reflects_iso f (SheafOfModules.toSheaf O)

/-! ### The counit -/

/-- On presheaves of abelian groups $j^*$ is the composition with `Opens U ⥤ Opens X`. -/
theorem toAb_jStar_map {M N : SheafOfModules.{u} O} (f : M ⟶ N) :
    (toAb (resRing U O)).map ((jStar U O).map f) =
      Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((toAb O).map f) :=
  rfl

/-- If $G_x = 0$ for every $x \notin U$, then $j_! j^* G \to G$ is an isomorphism ([Stacks
Project, Tag 00AB](https://stacks.math.columbia.edu/tag/00AB)). -/
theorem counit_isIso_of_stalk_isZero (G : SheafOfModules.{u} O)
    (hG : ∀ x : X, x ∉ U → IsZero (TopCat.Presheaf.stalk (X := X) G.val.presheaf x)) :
    IsIso ((jShriekAdjunction U O).counit.app G) := by
  have := isIso_jShriekAdjunction_unit U O
  set φ := (jShriekAdjunction U O).counit.app G
  refine isIso_of_stalk_isIso O φ fun x ↦ ?_
  by_cases hx : x ∈ U
  · have hR : IsIso ((jStar U O).map φ) :=
      isIso_of_hom_comp_eq_id _ ((jShriekAdjunction U O).right_triangle_components G)
    have : IsIso (Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((toAb O).map φ)) := by
      rw [← toAb_jStar_map U O φ]
      exact Functor.map_isIso _ _
    simpa using (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff U _ _
      ((toAb O).map φ) ⟨x, hx⟩).mp inferInstance
  · exact (isZero_stalk_jShriek U O ((jStar U O).obj G) x hx).isIso (hG x hx) _

end ExtensionByZeroModules
