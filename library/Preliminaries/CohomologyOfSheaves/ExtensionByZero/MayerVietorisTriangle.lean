/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/MayerVietorisTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
import Preliminaries.DerivedCategories.DerivedCategory.BicartesianSquareTriangle
import Preliminaries.SheavesOfModules.StalkAcyclic
import Preliminaries.Tags.StacksAttribute

/-!
# The Mayer-Vietoris triangle for the extension by zero

Let $X = U \cup V$ and let $\mathcal O$ be a sheaf of rings on $X$.  For $K \in D(\mathcal O)$ there
is a distinguished triangle, functorial in $K$, $$j_{U \cap V !} (K|_{U \cap V}) \to j_{U !} (K|_U)
\oplus j_{V !} (K|_V) \to K \to j_{U \cap V !} (K|_{U \cap V})[1].$$ It comes from the exact
sequences $0 \to j_{U \cap V !} (\mathcal M|_{U \cap V}) \to j_{U !} (\mathcal M|_U) \oplus j_{V !}
(\mathcal M|_V) \to \mathcal M \to 0$, where exactness is checked on stalks.

## Main definitions

* `DCAG.ExtensionByZero.homotopyExtensionRestriction`: the functor $K \mapsto j_{U !} (K|_U)$ from
  the homotopy category to $D(\mathcal O)$.
* `DCAG.ExtensionByZero.derivedExtensionRestrictionCounit`: the morphism from its derived functor to
  the identity.
* `DCAG.ExtensionByZero.extensionRestrictionInclusion`: the morphism
  $j_{W !} (\mathcal M|_W) \to j_{U !} (\mathcal M|_U)$ for $W \subseteq U$.

## Main results

* `DCAG.ExtensionByZero.distinguished_extensionRestriction_triangle`: the Mayer-Vietoris triangle.

## References

* [Stacks Project, Tag 08BU](https://stacks.math.columbia.edu/tag/08BU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Topology (openSubspace)
open CategoryTheory.Pretriangulated
open ExtensionByZeroModules

universe u

namespace DCAG.ExtensionByZero

attribute [local instance] HasDerivedCategory.standard

/-! ### The functors and the counits -/

-- An abbreviation: the instances for composites of functors apply to it.
/-- The functor $K \mapsto j_{U !} (K|_U)$ from the homotopy category to the derived category. -/
abbrev homotopyExtensionRestriction {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    HomotopyCategory (SheafOfModules.{u} O) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{u} O) :=
  (jStar U O ⋙ jShriek U O).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh

/-- The identity functor of sheaves of modules induces the identity of the homotopy category. -/
def homotopyIdentityComparison {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    (𝟭 (SheafOfModules.{u} O)).mapHomotopyCategory (ComplexShape.up ℤ) ⟶
      𝟭 (HomotopyCategory (SheafOfModules.{u} O) (ComplexShape.up ℤ)) where
  app K := 𝟙 K
  naturality := by
    rintro ⟨K⟩ ⟨L⟩ ⟨f⟩
    rfl

/-- The morphism $j_{U !} (K|_U) \to K$, for $K$ in the homotopy category. -/
def homotopyExtensionRestrictionCounit {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    homotopyExtensionRestriction O U ⟶ DerivedCategory.Qh :=
  Functor.whiskerRight
    (NatTrans.mapHomotopyCategory (jShriekAdjunction U O).counit (ComplexShape.up ℤ) ≫
      homotopyIdentityComparison O)
    DerivedCategory.Qh

/-- The morphism from the derived functor of $K \mapsto j_{U !} (K|_U)$ to the identity. -/
def derivedExtensionRestrictionCounit {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    (DU : DerivedCategory (SheafOfModules.{u} O) ⥤
      DerivedCategory (SheafOfModules.{u} O))
    (aU : homotopyExtensionRestriction O U ⟶ DerivedCategory.Qh ⋙ DU)
    [DU.IsRightDerivedFunctor aU
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))] :
    DU ⟶ 𝟭 (DerivedCategory (SheafOfModules.{u} O)) :=
  DU.rightDerivedDesc aU
    (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))
    (𝟭 (DerivedCategory (SheafOfModules.{u} O)))
    (homotopyExtensionRestrictionCounit O U)

/-- The morphism $j_{W !} (\mathcal M|_W) \to j_{U !} (\mathcal M|_U)$ for $W \subseteq U$. -/
def extensionRestrictionInclusion {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W U : Opens X) (hWU : W ≤ U) :
    (jStar W O ⋙ jShriek W O) ⟶ (jStar U O ⋙ jShriek U O) := by
  let GW := jStar W O ⋙ jShriek W O
  let GU := jStar U O ⋙ jShriek U O
  let e : (GW ⋙ GU) ≅ GW := NatIso.ofComponents
    (fun E ↦ by
      letI : IsIso ((jShriekAdjunction U O).counit.app (GW.obj E)) :=
        counit_isIso_of_stalk_isZero U O (GW.obj E) (fun x hx ↦
          isZero_stalk_jShriek W O ((jStar W O).obj E) x (fun hxW ↦ hx (hWU hxW)))
      exact asIso ((jShriekAdjunction U O).counit.app (GW.obj E)))
    (by simp [Functor.comp_map])
  exact e.inv ≫ Functor.whiskerRight (jShriekAdjunction W O).counit GU ≫
    (Functor.leftUnitor GU).hom

/-- The morphism $j_{W !} (\mathcal M|_W) \to j_{U !} (\mathcal M|_U)$ is compatible with the
morphisms to $\mathcal M$. -/
theorem extensionRestrictionInclusion_fac {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W U : Opens X) (hWU : W ≤ U) (E : SheafOfModules.{u} O) :
    (extensionRestrictionInclusion O W U hWU).app E ≫
        (jShriekAdjunction U O).counit.app E =
      (jShriekAdjunction W O).counit.app E := by
  let GW := jStar W O ⋙ jShriek W O
  have : IsIso ((jShriekAdjunction U O).counit.app (GW.obj E)) :=
    counit_isIso_of_stalk_isZero U O (GW.obj E) fun x hx ↦
      isZero_stalk_jShriek W O ((jStar W O).obj E) x fun hxW ↦ hx (hWU hxW)
  simp [extensionRestrictionInclusion, NatIso.ofComponents, Category.assoc]

/-! ### Exactness for sheaves -/

/-- The morphism $j_{U !} (\mathcal M|_U) \to \mathcal M$ is an isomorphism on the stalks at the
points of $U$. -/
private theorem isIso_stalk_extensionRestrictionCounit_of_mem {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    (E : SheafOfModules.{u} O) (x : X) (hx : x ∈ U) :
    IsIso ((AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor O x).map
      ((jShriekAdjunction U O).counit.app E)) := by
  let φ := (jShriekAdjunction U O).counit.app E
  have := isIso_jShriekAdjunction_unit U O
  have hR : IsIso ((jStar U O).map φ) :=
    isIso_of_hom_comp_eq_id _ ((jShriekAdjunction U O).right_triangle_components E)
  have hab : IsIso ((toAb (resRing U O)).map ((jStar U O).map φ)) :=
    Functor.map_isIso _ _
  have hwhisk : IsIso (Functor.whiskerLeft (TopCat.Presheaf.imF U).op
      ((toAb O).map φ)) := by
    rw [← toAb_jStar_map U O φ]
    exact hab
  have hw := Functor.map_isIso
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (⟨x, hx⟩ : openSubspace U))
    (Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((toAb O).map φ))
  have hpoint := (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff U _ _
    ((toAb O).map φ) ⟨x, hx⟩).mp hw
  change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((toAb O).map φ))
  simpa [toAb, Functor.comp_map] using hpoint

/-- For $x \in V$ the morphism $j_{U \cap V !} (\mathcal M|_{U \cap V}) \to j_{U !} (\mathcal M|_U)$
is an isomorphism on the stalks at $x$. -/
private theorem isIso_stalkFunctor_map_inclusion {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {W U V : Opens X} (hWU : W ≤ U)
    (hW : U ⊓ V ≤ W) (E : SheafOfModules.{u} O) {x : X} (hx : x ∈ V) :
    IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map
      ((extensionRestrictionInclusion O W U hWU).app E)) := by
  let F := AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor O x
  suffices h : IsIso (F.map ((extensionRestrictionInclusion O W U hWU).app E)) from
    have : IsIso ((forget₂ _ AddCommGrpCat.{u}).map
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map
        ((extensionRestrictionInclusion O W U hWU).app E))) := h
    isIso_of_reflects_iso _ (forget₂ _ AddCommGrpCat.{u})
  by_cases hxU : x ∈ U
  · have := isIso_stalk_extensionRestrictionCounit_of_mem O W E x (hW ⟨hxU, hx⟩)
    have := isIso_stalk_extensionRestrictionCounit_of_mem O U E x hxU
    have h : F.map ((extensionRestrictionInclusion O W U hWU).app E) ≫
        F.map ((jShriekAdjunction U O).counit.app E) =
        F.map ((jShriekAdjunction W O).counit.app E) := by
      rw [← F.map_comp, extensionRestrictionInclusion_fac]
    exact IsIso.of_isIso_fac_right h
  · exact isIso_of_source_target_iso_zero _
      (isZero_stalk_jShriek W O _ x fun h ↦ hxU (hWU h)).isoZero
      (isZero_stalk_jShriek U O _ x hxU).isoZero

/-- The morphism $j_{U !} (\mathcal M|_U) \to \mathcal M$ is an isomorphism on the stalk modules at
the points of $U$. -/
private theorem isIso_stalkFunctor_map_counit {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
    (E : SheafOfModules.{u} O) {x : X} (hx : x ∈ U) :
    IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map
      ((jShriekAdjunction U O).counit.app E)) :=
  have : IsIso ((forget₂ _ AddCommGrpCat.{u}).map
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map
        ((jShriekAdjunction U O).counit.app E))) :=
    isIso_stalk_extensionRestrictionCounit_of_mem O U E x hx
  isIso_of_reflects_iso _ (forget₂ _ AddCommGrpCat.{u})

section Cover

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U V : Opens X)

private theorem inclusion_comp_counit_eq :
    extensionRestrictionInclusion O (U ⊓ V) U inf_le_left ≫ (jShriekAdjunction U O).counit =
      extensionRestrictionInclusion O (U ⊓ V) V inf_le_right ≫ (jShriekAdjunction V O).counit := by
  ext1
  ext1 E
  exact (extensionRestrictionInclusion_fac O _ U _ E).trans
    (extensionRestrictionInclusion_fac O _ V _ E).symm

/-- If $X = U \cup V$, then $0 \to j_{U \cap V !} (\mathcal M|_{U \cap V}) \to j_{U !} (\mathcal
M|_U) \oplus j_{V !} (\mathcal M|_V) \to \mathcal M \to 0$ is exact. -/
private theorem shortExact_extensionRestriction (hUV : U ⊔ V = ⊤) (E : SheafOfModules.{u} O) :
    (CommSq.mk (congr_app (inclusion_comp_counit_eq O U V) E)).shortComplex.ShortExact := by
  refine (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact _).2
    fun x ↦ ?_
  let sq := CommSq.mk (congr_app (inclusion_comp_counit_eq O U V) E)
  let F := AlgebraicGeometry.SheafOfModules.stalkFunctor O x
  refine ShortComplex.shortExact_of_iso (sq.shortComplexMapIso F).symm ?_
  obtain hx | hx : x ∈ U ∨ x ∈ V := by simp [← Opens.mem_sup, hUV]
  · have := isIso_stalkFunctor_map_inclusion O (V := U) (inf_le_right : U ⊓ V ≤ V)
      (inf_comm V U).le E hx
    have := isIso_stalkFunctor_map_counit O E hx
    exact CommSq.shortExact_shortComplex_of_isIso' (sq.map F)
  · have := isIso_stalkFunctor_map_inclusion O (V := V) (inf_le_left : U ⊓ V ≤ U) le_rfl E hx
    have := isIso_stalkFunctor_map_counit O E hx
    exact CommSq.shortExact_shortComplex_of_isIso (sq.map F)

end Cover

/-! ### The triangle -/

section Derived

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
  (DU : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} O))
  (aU : homotopyExtensionRestriction O U ⟶ DerivedCategory.Qh ⋙ DU)
  [DU.IsRightDerivedFunctor aU
    (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))]

include O U in
/-- The functor $K \mapsto j_{U !} (K|_U)$ is exact, so it agrees with its derived functor. -/
private theorem isIso_of_isRightDerivedFunctor : IsIso aU := by
  obtain ⟨_, _, _⟩ := jStar_additive_and_exact O U
  obtain ⟨_, _, _⟩ := jShriek_additive_and_exact O U
  refine Functor.isIso_of_isRightDerivedFunctor_of_inverts
    (W := HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)) DU aU ?_
  exact (MorphismProperty.IsInvertedBy.iff_of_iso _
    (jStar U O ⋙ jShriek U O).mapDerivedCategoryFactorsh).1
      (MorphismProperty.IsInvertedBy.of_comp _ _ (Localization.inverts DerivedCategory.Qh _) _)

private theorem comp_eq_of_squares {C : Type*} [Category* C] {x x' y y' z z' w w' : C} {ι : x ⟶ y}
    {ι' : x' ⟶ y'} {g : x ⟶ x'} {m : y ⟶ y'} {α : y ⟶ z} {α' : y' ⟶ z'} {δ : z ⟶ w} {δ' : z' ⟶ w'}
    {τ : w ⟶ w'} {τ' : z ⟶ z'} (h₁ : g ≫ ι' = ι ≫ m) (h₂ : m ≫ α' = α ≫ τ')
    (h₃ : τ' ≫ δ' = δ ≫ τ) : g ≫ ι' ≫ α' ≫ δ' = (ι ≫ α ≫ δ) ≫ τ := by
  rw [← Category.assoc g, h₁, Category.assoc, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- The isomorphism of $j_{U !} (K|_U)$ with the value of the derived functor at a complex $K$. -/
private def complexExtensionRestrictionIso :
    (jStar U O ⋙ jShriek U O).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ≅
      DerivedCategory.Q ⋙ DU :=
  have := isIso_of_isRightDerivedFunctor O U DU aU
  let e := DerivedCategory.quotientCompQhIso (SheafOfModules.{u} O)
  NatIso.ofComponents
    (fun K ↦ (e.app _).symm ≪≫ asIso (aU.app ((HomotopyCategory.quotient _ _).obj K)) ≪≫
      DU.mapIso (e.app K))
    (fun {K L} f ↦ comp_eq_of_squares
      (e.inv.naturality (((jStar U O ⋙ jShriek U O).mapHomologicalComplex _).map f))
      (aU.naturality ((HomotopyCategory.quotient _ _).map f))
      (by
        have h := congrArg DU.map (e.hom.naturality f)
        rwa [DU.map_comp, DU.map_comp] at h))

private theorem complexExtensionRestrictionIso_hom_app_counit
    (K : CochainComplex (SheafOfModules.{u} O) ℤ) :
    (complexExtensionRestrictionIso O U DU aU).hom.app K ≫
      (derivedExtensionRestrictionCounit O U DU aU).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
        (DerivedCategory.mapComplexToSelf (jShriekAdjunction U O).counit K) := by
  let e := DerivedCategory.quotientCompQhIso (SheafOfModules.{u} O)
  have h : aU ≫ Functor.whiskerLeft DerivedCategory.Qh
      (derivedExtensionRestrictionCounit O U DU aU) =
      homotopyExtensionRestrictionCounit O U := Functor.rightDerived_fac DU aU _ _ _
  refine (comp_eq_of_squares (α' := 𝟙 _) (δ' := e.hom.app K)
    (e.inv.naturality (DerivedCategory.mapComplexToSelf (jShriekAdjunction U O).counit K))
    ((Category.comp_id _).trans (congr_app h ((HomotopyCategory.quotient _ _).obj K)).symm)
    ((derivedExtensionRestrictionCounit O U DU aU).naturality (e.hom.app K)).symm).symm.trans ?_
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
    (e.inv_hom_id_app K))).trans (Category.comp_id _)

/-- The morphism of derived functors induced by $j_{W !} (K|_W) \to j_{U !} (K|_U)$. -/
private def derivedExtensionRestrictionInclusion {W : Opens X} (hWU : W ≤ U)
    (DW : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} O))
    (aW : homotopyExtensionRestriction O W ⟶ DerivedCategory.Qh ⋙ DW)
    [DW.IsRightDerivedFunctor aW
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))] : DW ⟶ DU :=
  DW.rightDerivedDesc aW
    (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)) DU
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory (extensionRestrictionInclusion O W U hWU)
      (ComplexShape.up ℤ)) DerivedCategory.Qh ≫ aU)

private theorem complexExtensionRestrictionIso_hom_app_inclusion {W : Opens X} (hWU : W ≤ U)
    (DW : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} O))
    (aW : homotopyExtensionRestriction O W ⟶ DerivedCategory.Qh ⋙ DW)
    [DW.IsRightDerivedFunctor aW
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))]
    (K : CochainComplex (SheafOfModules.{u} O) ℤ) :
    (complexExtensionRestrictionIso O W DW aW).hom.app K ≫
      (derivedExtensionRestrictionInclusion O U DU aU hWU DW aW).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (extensionRestrictionInclusion O W U hWU) (ComplexShape.up ℤ)).app K) ≫
        (complexExtensionRestrictionIso O U DU aU).hom.app K := by
  let e := DerivedCategory.quotientCompQhIso (SheafOfModules.{u} O)
  have h : aW ≫ Functor.whiskerLeft DerivedCategory.Qh
      (derivedExtensionRestrictionInclusion O U DU aU hWU DW aW) =
      Functor.whiskerRight (NatTrans.mapHomotopyCategory (extensionRestrictionInclusion O W U hWU)
        (ComplexShape.up ℤ)) DerivedCategory.Qh ≫ aU := Functor.rightDerived_fac DW aW _ _ _
  exact (comp_eq_of_squares
    (e.inv.naturality ((NatTrans.mapHomologicalComplex
      (extensionRestrictionInclusion O W U hWU) (ComplexShape.up ℤ)).app K))
    (congr_app h ((HomotopyCategory.quotient _ _).obj K)).symm
    ((derivedExtensionRestrictionInclusion O U DU aU hWU DW aW).naturality (e.hom.app K)).symm).symm

private theorem derivedExtensionRestrictionInclusion_comp_counit {W : Opens X} (hWU : W ≤ U)
    (DW : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} O))
    (aW : homotopyExtensionRestriction O W ⟶ DerivedCategory.Qh ⋙ DW)
    [DW.IsRightDerivedFunctor aW
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))] :
    derivedExtensionRestrictionInclusion O U DU aU hWU DW aW ≫
      derivedExtensionRestrictionCounit O U DU aU =
      derivedExtensionRestrictionCounit O W DW aW := by
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))
  intro K
  rw [← cancel_epi ((complexExtensionRestrictionIso O W DW aW).hom.app K), NatTrans.comp_app,
    ← Category.assoc, complexExtensionRestrictionIso_hom_app_inclusion, Category.assoc,
    complexExtensionRestrictionIso_hom_app_counit, complexExtensionRestrictionIso_hom_app_counit,
    ← Functor.map_comp]
  congr 1
  ext n : 1
  exact extensionRestrictionInclusion_fac O W U hWU (K.X n)

end Derived

/-- Let $X = U \cup V$ and let $D_U$, $D_V$ and $D_{U \cap V}$ be the derived functors of $K \mapsto
j_{W !} (K|_W)$ for $W = U$, $V$ and $U \cap V$.  There are distinguished triangles $D_{U \cap V}(K)
\to D_U(K) \oplus D_V(K) \to K \to D_{U \cap V}(K)[1]$, functorial in $K \in D(\mathcal O)$.  The
second morphism is given by the counits, and the first is compatible with them, up to the sign $-1$
on $D_V$. -/
@[stacks 08BU]
theorem distinguished_extensionRestriction_triangle {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (DU DV DUV : DerivedCategory (SheafOfModules.{u} O) ⥤
      DerivedCategory (SheafOfModules.{u} O))
    (aU : homotopyExtensionRestriction O U ⟶ DerivedCategory.Qh ⋙ DU)
    (aV : homotopyExtensionRestriction O V ⟶ DerivedCategory.Qh ⋙ DV)
    (aUV : homotopyExtensionRestriction O (U ⊓ V) ⟶ DerivedCategory.Qh ⋙ DUV)
    [DU.IsRightDerivedFunctor aU
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))]
    [DV.IsRightDerivedFunctor aV
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))]
    [DUV.IsRightDerivedFunctor aUV
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))] :
    ∃ (iU : DUV ⟶ DU) (iV : DUV ⟶ DV)
      (δ : 𝟭 (DerivedCategory (SheafOfModules.{u} O)) ⟶
        DUV ⋙ shiftFunctor (DerivedCategory (SheafOfModules.{u} O)) (1 : ℤ)),
      (iU ≫ derivedExtensionRestrictionCounit O U DU aU =
          derivedExtensionRestrictionCounit O (U ⊓ V) DUV aUV) ∧
      (iV ≫ derivedExtensionRestrictionCounit O V DV aV =
          -derivedExtensionRestrictionCounit O (U ⊓ V) DUV aUV) ∧
      (∀ E, Triangle.mk (biprod.lift (iU.app E) (iV.app E))
        (biprod.desc ((derivedExtensionRestrictionCounit O U DU aU).app E)
          ((derivedExtensionRestrictionCounit O V DV aV).app E)) (δ.app E) ∈
          distTriang (DerivedCategory (SheafOfModules.{u} O))) := by
  let iU := derivedExtensionRestrictionInclusion O U DU aU inf_le_left DUV aUV
  let iV := derivedExtensionRestrictionInclusion O V DV aV inf_le_right DUV aUV
  obtain ⟨δ, hδ⟩ := DerivedCategory.exists_natTrans_mem_distTriang_of_commSq
    (complexExtensionRestrictionIso O (U ⊓ V) DUV aUV) (complexExtensionRestrictionIso O U DU aU)
    (complexExtensionRestrictionIso O V DV aV) (inclusion_comp_counit_eq O U V)
    (shortExact_extensionRestriction O U V hUV)
    (complexExtensionRestrictionIso_hom_app_inclusion O U DU aU inf_le_left DUV aUV)
    (complexExtensionRestrictionIso_hom_app_inclusion O V DV aV inf_le_right DUV aUV)
    (complexExtensionRestrictionIso_hom_app_counit O U DU aU)
    (complexExtensionRestrictionIso_hom_app_counit O V DV aV)
  refine ⟨iU, -iV, δ,
    derivedExtensionRestrictionInclusion_comp_counit O U DU aU inf_le_left DUV aUV,
    ?_, hδ⟩
  rw [Preadditive.neg_comp, derivedExtensionRestrictionInclusion_comp_counit]

end DCAG.ExtensionByZero

end
