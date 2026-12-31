/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/PowerTorsionRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.PowerTorsionDescent
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.MoreOnAlgebra.PowerLift.HomTorsion

/-!
# Power-torsion of morphism groups, and restriction to open subsets

Let $\mathcal O$ be a sheaf of commutative rings on $X$, $a$ a global section and $E, F \in
D(\mathcal O)$.  If $X = U \cup V$ and on each of $U$, $V$ and $U \cap V$ every morphism from a
shift of $E$ to $F$ is killed by a power of $a$, then so is every morphism $E[n] \to F$.

The restriction $D(\mathcal O) \to D(\mathcal O_U)$ is semilinear for $a \mapsto a|_U$, and it is
right adjoint to the extension by zero.  So the assumption on $U$ is a statement about $j_{U!}
(E|_U)$, to which the Mayer-Vietoris triangle applies.

## Main definitions

* `DCAG.ExtensionByZero.restrictGlobalSection`, `DCAG.ExtensionByZero.restrictGlobalSectionHom`: the
  restriction $a \mapsto a|_U$ of global sections.

## Main results

* `DCAG.ExtensionByZero.derivedRestriction_map_smul`: $(a \varphi)|_U = a|_U \varphi|_U$.
* `DCAG.ExtensionByZero.homPowerTorsion_jShriek`: power-torsion of the morphisms $A \to F|_U$ gives
  that of the morphisms $j_{U!} A \to F$.
* `DCAG.ExtensionByZero.homPowerTorsion_of_restrictions`: the statement for a covering $X = U \cup
  V$.

## References

* [Stacks Project, Tag 08EJ](https://stacks.math.columbia.edu/tag/08EJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open DCAG.Topology (openSubspace)
open Opposite
open DCAG.Cohomology.SiteModules
open ExtensionByZeroModules
open scoped IsMulCommutative

universe u

namespace DCAG.Koszul.PowerLift

/-- The conjugate of $r \cdot \mathrm{id}_A$ by an isomorphism $A \cong B$ is
$r \cdot \mathrm{id}_B$. -/
theorem smul_id_conj {R : Type*} [CommRing R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] {A B : C} (e : A ≅ B) (r : R) : e.inv ≫ (r • 𝟙 A) ≫ e.hom = r • 𝟙 B := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]

end DCAG.Koszul.PowerLift

namespace DCAG.ExtensionByZero

open DCAG.Koszul.PowerLift

attribute [local instance] HasDerivedCategory.standard jStar_preservesFiniteLimits
  jStar_preservesFiniteColimits

section Restrict

variable {X : TopCat.{u}} (U : Opens X) (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The restriction $a|_U$ of a global section $a$ of $\mathcal O$. -/
def restrictGlobalSection (a : GlobalSectionRing O) : GlobalSectionRing (resRing U O) :=
  ⟨fun W ↦ a.1 (op ((TopCat.Presheaf.imF U).obj W.unop)),
    fun {_ _} f ↦ a.2 ((TopCat.Presheaf.imF U).op.map f)⟩

/-- The restriction of global sections to $U$, as a ring homomorphism. -/
def restrictGlobalSectionHom :
    GlobalSectionRing O →+* GlobalSectionRing (resRing U O) where
  toFun := restrictGlobalSection U O
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The value of `restrictGlobalSectionHom` at $a$ is $a|_U$. -/
@[simp]
theorem restrictGlobalSectionHom_apply (a : GlobalSectionRing O) :
    restrictGlobalSectionHom U O a = restrictGlobalSection U O a := rfl


/-- $(a^k)|_U = (a|_U)^k$. -/
@[simp]
theorem restrictGlobalSection_pow (a : GlobalSectionRing O) (k : ℕ) :
    restrictGlobalSection U O (a ^ k) = restrictGlobalSection U O a ^ k :=
  Subtype.ext (funext fun _ ↦ rfl)

variable [∀ Y : (Opens X)ᵒᵖ, IsMulCommutative (O.obj.obj Y)]

/-- If the rings of sections of $\mathcal O$ are commutative, then so are those of $\mathcal
O_U$. -/
instance resRing_isMulCommutative :
    ∀ W : (Opens (openSubspace U))ᵒᵖ, IsMulCommutative ((resRing U O).obj.obj W) :=
  fun W ↦
    inferInstanceAs (IsMulCommutative (O.obj.obj (op ((TopCat.Presheaf.imF U).obj W.unop))))

/-- The restriction to $U$ of the multiplication by $a$ on $\mathcal M$ is the multiplication by
$a|_U$. -/
theorem jStar_map_globalSmul (a : GlobalSectionRing O) (M : SheafOfModules.{u} O) :
    (jStar U O).map (globalSmul O a M) =
      globalSmul (resRing U O) (restrictGlobalSection U O a) ((jStar U O).obj M) := by
  ext W x
  rfl

/-- The restriction to $U$ of $a \cdot \mathrm{id}_{\mathcal M}$ is $a|_U \cdot \mathrm{id}$. -/
theorem jStar_map_smul_id (a : GlobalSectionRing O) (M : SheafOfModules.{u} O) :
    (jStar U O).map (a • 𝟙 M) = restrictGlobalSection U O a • 𝟙 ((jStar U O).obj M) := by
  rw [← globalSmul_eq_smul_id, jStar_map_globalSmul, globalSmul_eq_smul_id]

/-- The restriction to $U$ of $a \cdot \mathrm{id}_K$, for a complex $K$, is
$a|_U \cdot \mathrm{id}$. -/
theorem mapHomologicalComplex_jStar_smul_id (a : GlobalSectionRing O)
    (K : CochainComplex (SheafOfModules.{u} O) ℤ) :
    ((jStar U O).mapHomologicalComplex (ComplexShape.up ℤ)).map (a • 𝟙 K) =
      restrictGlobalSection U O a • 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun i ↦ by
    simpa using jStar_map_smul_id U O a (K.X i)

/-- The restriction to $U$ of $a \cdot \mathrm{id}_K$ in $D(\mathcal O)$, for a complex $K$, is
$a|_U \cdot \mathrm{id}$. -/
theorem derivedRestriction_map_smul_id_Q (a : GlobalSectionRing O)
    (K : CochainComplex (SheafOfModules.{u} O) ℤ) :
    (derivedRestriction O U).map (a • 𝟙 (DerivedCategory.Q.obj K)) =
      restrictGlobalSection U O a • 𝟙 ((derivedRestriction O U).obj
        (DerivedCategory.Q.obj K)) := by
  have hnat := (jStar U O).mapDerivedCategoryFactors_hom_naturality (a • 𝟙 K)
  simp only [mapHomologicalComplex_jStar_smul_id, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id, Linear.comp_smul] at hnat
  refine (cancel_mono ((jStar U O).mapDerivedCategoryFactors.hom.app K)).1 ?_
  rw [hnat, Linear.smul_comp, Category.id_comp]
  exact congrArg _ (Category.comp_id _)

/-- The restriction to $U$ of $a \cdot \mathrm{id}_M$, for $M \in D(\mathcal O)$, is
$a|_U \cdot \mathrm{id}$. -/
theorem derivedRestriction_map_smul_id (a : GlobalSectionRing O)
    (M : DerivedCategory (SheafOfModules.{u} O)) :
    (derivedRestriction O U).map (a • 𝟙 M) =
      restrictGlobalSection U O a • 𝟙 ((derivedRestriction O U).obj M) := by
  have e := DerivedCategory.Q.objObjPreimageIso M
  rw [← smul_id_conj e a, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    derivedRestriction_map_smul_id_Q]
  exact smul_id_conj ((derivedRestriction O U).mapIso e) _

/-- $(a \varphi)|_U = a|_U \varphi|_U$ for a morphism $\varphi$ of $D(\mathcal O)$. -/
theorem derivedRestriction_map_smul (a : GlobalSectionRing O)
    {M N : DerivedCategory (SheafOfModules.{u} O)} (φ : M ⟶ N) :
    (derivedRestriction O U).map (a • φ) =
      restrictGlobalSection U O a • (derivedRestriction O U).map φ := by
  have h : a • φ = (a • 𝟙 M) ≫ φ := by rw [Linear.smul_comp, Category.id_comp]
  rw [h, CategoryTheory.Functor.map_comp, derivedRestriction_map_smul_id]
  simp only [Linear.smul_comp, Category.id_comp]

/-- If every morphism $A \to F|_U$ is killed by a power of $a|_U$, then every morphism
$j_{U!} A \to F$ is killed by a power of $a$. -/
theorem homPowerTorsion_jShriek (a : GlobalSectionRing O)
    (A : DerivedCategory (SheafOfModules.{u} (resRing U O)))
    (F : DerivedCategory (SheafOfModules.{u} O))
    (h : HomPowerTorsion (restrictGlobalSection U O a) A ((derivedRestriction O U).obj F)) :
    HomPowerTorsion a ((jShriek U O).mapDerivedCategory.obj A) F := by
  intro φ
  obtain ⟨k, hk⟩ := h ((jShriekAdjunction U O).mapDerivedCategory.homEquiv A F φ)
  refine ⟨k, (jShriekAdjunction U O).mapDerivedCategory.homEquiv A F |>.injective ?_⟩
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, CategoryTheory.Functor.map_zero,
    comp_zero, derivedRestriction_map_smul, restrictGlobalSection_pow, Linear.comp_smul]
  rwa [Adjunction.homEquiv_apply] at hk

/-- If every morphism $E|_U[n] \to F|_U$ is killed by a power of $a|_U$, for all $n$, then every
morphism $(j_{U!} (E|_U))[n] \to F$ is killed by a power of $a$. -/
theorem homPowerTorsion_derivedExtensionRestriction (a : GlobalSectionRing O)
    (E F : DerivedCategory (SheafOfModules.{u} O))
    (h : ∀ n : ℤ, HomPowerTorsion (restrictGlobalSection U O a)
      (((derivedRestriction O U).obj E)⟦n⟧) ((derivedRestriction O U).obj F)) (n : ℤ) :
    HomPowerTorsion a (((derivedExtensionRestriction O U).obj E)⟦n⟧) F :=
  HomPowerTorsion.of_iso
    (((jShriek U O).mapDerivedCategory.commShiftIso n).app ((derivedRestriction O U).obj E))
    (homPowerTorsion_jShriek U O a (((derivedRestriction O U).obj E)⟦n⟧) F (h n))

end Restrict

/-- Let $X = U \cup V$ and $E, F \in D(\mathcal O)$. If on each of $U$, $V$ and $U \cap V$ every
morphism from a shift of the restriction of $E$ to that of $F$ is killed by a power of the
restriction of $a$, then every morphism $E[n] \to F$ is killed by a power of $a$. -/
theorem homPowerTorsion_of_restrictions {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [∀ Y : (Opens X)ᵒᵖ, IsMulCommutative (O.obj.obj Y)]
    (a : GlobalSectionRing O) (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (E F : DerivedCategory (SheafOfModules.{u} O))
    (hU : ∀ n : ℤ, HomPowerTorsion (restrictGlobalSection U O a)
      (((derivedRestriction O U).obj E)⟦n⟧) ((derivedRestriction O U).obj F))
    (hV : ∀ n : ℤ, HomPowerTorsion (restrictGlobalSection V O a)
      (((derivedRestriction O V).obj E)⟦n⟧) ((derivedRestriction O V).obj F))
    (hUV' : ∀ n : ℤ, HomPowerTorsion (restrictGlobalSection (U ⊓ V) O a)
      (((derivedRestriction O (U ⊓ V)).obj E)⟦n⟧) ((derivedRestriction O (U ⊓ V)).obj F))
    (n : ℤ) : HomPowerTorsion a (E⟦n⟧) F :=
  homPowerTorsion_of_cover O a U V hUV E F
    (homPowerTorsion_derivedExtensionRestriction U O a E F hU)
    (homPowerTorsion_derivedExtensionRestriction V O a E F hV)
    (homPowerTorsion_derivedExtensionRestriction (U ⊓ V) O a E F hUV') n

end DCAG.ExtensionByZero

end
