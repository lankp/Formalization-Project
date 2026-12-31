/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/InvertibleObjectsLocalPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalHomotopy
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalPairing
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.TensorProduct
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsGlobalSplitting
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsPairedSplitting
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalLifting
public import Preliminaries.DerivedCategories.DerivedCategory.MapsInverseUpToHomotopy
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras

/-!
# A derived isomorphism of strictly perfect complexes is locally a homotopy equivalence

Let `(C, O)` be a ringed site, `U` an object of `C`, and `A`, `B` strictly perfect complexes of
`O|_U`-modules which are isomorphic in `D(O|_U)`. Then along the arrows of a covering sieve of `U`
the restrictions of `A` and `B` are homotopy equivalent.

The isomorphism is a map of complexes along a covering (Stacks 08FR (1)), so is its inverse along
a refinement, and the two composites differ from the identities by maps killed in the derived
category, which are null-homotopic along a further refinement (Stacks 08FR (2)). This is the
step of the proof of `(1) ⟹ (2)` of Stacks 0FPY which turns the isomorphism
`O → M ⊗^L N` into maps of complexes `α`, `β` with `β ∘ α = 1` and `α ∘ β` homotopic to `1`.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace AlgebraicGeometry.RingedSite.InvertibleDerived

open CategoryTheory.Functor (Q_map_comp_eq_id_of_factors mapHomotopyEquivOfNullHomotopic)

attribute [local instance] DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits

variable (X : RingedSite.{u, u, u})
  [∀ W : X.C, HasSheafify (X.J.over W) AddCommGrpCat.{u}]
  [∀ W : X.C, (X.J.over W).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of complexes of `O|_U`-modules along an arrow `V ⟶ U` of the site. -/
abbrev restr {U V : X.C} (f : V ⟶ U) :
    CochainComplex (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) ℤ :=
  (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) f).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- Restricting twice is restricting along the composite. -/
def restrCompIso {U V W : X.C} (f : V ⟶ U) (g : W ⟶ V) :
    restr X f ⋙ restr X g ≅ restr X (g ≫ f) :=
  Functor.mapHomologicalComplexCompIso
    (DCAG.SheafOfModules.overMapCompIso (DCAG.SheafOfModules.Tensor.ringSheaf X.O) f g)
    (ComplexShape.up ℤ)

/-- The sieve of arrows along which two complexes of `O|_U`-modules restrict to homotopy
equivalent complexes. -/
def homotopyEquivSieve (U : X.C)
    (A B : CochainComplex
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) ℤ) :
    Sieve U where
  arrows V f := Nonempty (HomotopyEquiv ((restr X f).obj A) ((restr X f).obj B))
  downward_closed := by
    rintro V W f ⟨h⟩ g
    exact ⟨(HomotopyEquiv.ofIso ((restrCompIso X f g).app A).symm).trans
      (((SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        g).mapHomotopyEquiv h).trans
        (HomotopyEquiv.ofIso ((restrCompIso X f g).app B)))⟩

private theorem homotopyEquivSieve_mem_of_isIso_Q_map (V : X.C)
    {A B : CochainComplex
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) ℤ}
    (hA : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) A)
    (hB : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) B)
    [HasDerivedCategory.{d}
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V))]
    (a : A ⟶ B) [IsIso (DerivedCategory.Q.map a)] : homotopyEquivSieve X V A B ∈ X.J V := by
  obtain ⟨S₂, hS₂, hrep₂⟩ := SheafOfModules.exists_coveringSieve_Q_map
    (R := DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)
    (hD := fun _ ↦ HasDerivedCategory.standard _) hB (inv (DerivedCategory.Q.map a))
  refine X.J.transitive hS₂ _ fun W g hg => ?_
  let _ : HasDerivedCategory
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)) :=
    HasDerivedCategory.standard _
  obtain ⟨b, hb⟩ := hrep₂ g hg
  obtain ⟨e₁, e₂⟩ := Q_map_comp_eq_id_of_factors
    (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) a b hb
  have h1 : DerivedCategory.Q.map ((restr X g).map a ≫ b - 𝟙 _) = 0 := by
    rw [Functor.map_sub, e₁, CategoryTheory.Functor.map_id, sub_self]
  have h2 : DerivedCategory.Q.map (b ≫ (restr X g).map a - 𝟙 _) = 0 := by
    rw [Functor.map_sub, e₂, CategoryTheory.Functor.map_id, sub_self]
  obtain ⟨S₃, hS₃, hn₃⟩ := SheafOfModules.exists_coveringSieve_homotopy_zero_of_Q_map_eq_zero
    (SheafOfModules.isStrictlyPerfect_overMap (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g
      hA) _ h1
  obtain ⟨S₄, hS₄, hn₄⟩ := SheafOfModules.exists_coveringSieve_homotopy_zero_of_Q_map_eq_zero
    (SheafOfModules.isStrictlyPerfect_overMap (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g hB) _ h2
  refine X.J.superset_covering ?_ (X.J.intersection_covering hS₃ hS₄)
  rintro W' h ⟨h3, h4⟩
  obtain ⟨k₁⟩ := hn₃ h h3
  obtain ⟨k₂⟩ := hn₄ h h4
  let E := CategoryTheory.Functor.mapHomotopyEquivOfNullHomotopic
    (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) h) _ _ k₁ k₂
  exact ⟨((HomotopyEquiv.ofIso ((restrCompIso X g h).app A).symm).trans E).trans
    (HomotopyEquiv.ofIso ((restrCompIso X g h).app B))⟩

/-- **A derived isomorphism of strictly perfect complexes is locally a homotopy equivalence.** -/
theorem homotopyEquivSieve_mem (U : X.C)
    {A B : CochainComplex
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) ℤ}
    (hA : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) A)
    (hB : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) B)
    [HasDerivedCategory.{d}
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))]
    (φ : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj B) :
    homotopyEquivSieve X U A B ∈ X.J U := by
  obtain ⟨S₁, hS₁, hrep⟩ := SheafOfModules.exists_coveringSieve_Q_map
    (R := DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)
    (hD := fun _ ↦ HasDerivedCategory.standard _) hA φ.hom
  refine X.J.transitive hS₁ _ fun V f hf => ?_
  let _ : HasDerivedCategory
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) :=
    HasDerivedCategory.standard _
  obtain ⟨a, ha⟩ := hrep f hf
  let H := SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) f
  have hQa : IsIso (DerivedCategory.Q.map a) := by
    have : IsIso (H.mapDerivedCategoryFactors.hom.app A ≫ DerivedCategory.Q.map a) :=
      ha ▸ ((H.mapDerivedCategory.mapIso φ ≪≫ H.mapDerivedCategoryFactors.app B).isIso_hom)
    exact IsIso.of_isIso_comp_left (H.mapDerivedCategoryFactors.hom.app A) _
  refine X.J.superset_covering ?_ (homotopyEquivSieve_mem_of_isIso_Q_map X V
    (SheafOfModules.isStrictlyPerfect_overMap _ f hA)
    (SheafOfModules.isStrictlyPerfect_overMap _ f hB) a)
  rintro W g ⟨h⟩
  exact ⟨((HomotopyEquiv.ofIso ((restrCompIso X f g).app A).symm).trans h).trans
    (HomotopyEquiv.ofIso ((restrCompIso X f g).app B))⟩

/-! ### The image of an idempotent on the structure sheaf is freely generated over the corners -/

section Gen

variable {Y : RingedSite.{u, u, u}} [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

open DCAG.Cohomology.InvertibleDerived (splitObj splitι splitπ splitι_splitπ splitπ_splitι
  splitι_comp)

/-- A section of the unit module, read as a section of `O`. -/
abbrev ofUnitSec {T : Y.C}
    (a : (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).val.obj (op T)) :
    (Y.O.obj.obj (op T) : Type u) := a

/-- A section of `O`, read as a section of the unit module. -/
abbrev unitSec {T : Y.C} (a : (Y.O.obj.obj (op T) : Type u)) :
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).val.obj (op T) := a

private theorem bijective_smul_splitπ (s : GlobalSection Y)
    (hp : smulHom s (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ≫
      smulHom s (SheafOfModules.unit _) = smulHom s (SheafOfModules.unit _))
    (T : Y.C) ⦃W : Y.C⦄ (g : W ⟶ T) :
    Function.Bijective fun c : {a : (Y.O.obj.obj (op W) : Type u) // s.val (op W) * a = a} =>
      ringSec c.1 • ((splitObj (C := Mod Y.O) (smulHom s (SheafOfModules.unit _))).val.map g.op
        ((splitπ hp).val.app (op T) (unitSec 1)) :
          (splitObj (C := Mod Y.O) (smulHom s (SheafOfModules.unit _))).val.obj (op W)) := by
  let p := smulHom s (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  let π : SheafOfModules.unit _ ⟶ splitObj p := splitπ hp
  let ι : splitObj p ⟶ SheafOfModules.unit _ := splitι p
  have key : ∀ c : (Y.O.obj.obj (op W) : Type u),
      ringSec c • ((splitObj p).val.map g.op (π.val.app (op T) (unitSec 1)) :
        (splitObj p).val.obj (op W)) = π.val.app (op W) (unitSec c) := by
    intro c
    rw [← PresheafOfModules.naturality_apply]
    refine ((π.val.app (op W)).hom.map_smul _ _).symm.trans (congrArg (π.val.app (op W)) ?_)
    exact (congrArg (c * ·) (map_one (Y.O.obj.map g.op).hom)).trans (mul_one c)
  have hιπ : ∀ c : (Y.O.obj.obj (op W) : Type u),
      ι.val.app (op W) (π.val.app (op W) (unitSec c)) = unitSec (s.val (op W) * c) := fun c =>
    congrArg (fun φ : SheafOfModules.unit _ ⟶ SheafOfModules.unit _ => φ.val.app (op W) (unitSec c))
      (splitπ_splitι hp)
  have hπι : ∀ x, π.val.app (op W) (ι.val.app (op W) x) = x := fun x =>
    congrArg (fun φ : splitObj p ⟶ splitObj p => φ.val.app (op W) x) (splitι_splitπ hp)
  have hιs : ∀ x, unitSec (s.val (op W) * ofUnitSec (ι.val.app (op W) x)) =
      ι.val.app (op W) x := fun x =>
    congrArg (fun φ : splitObj p ⟶ SheafOfModules.unit _ => φ.val.app (op W) x) (splitι_comp hp)
  refine ⟨fun a b h => Subtype.ext ?_, fun x =>
    ⟨⟨ofUnitSec (ι.val.app (op W) x), congrArg ofUnitSec (hιs x)⟩, (key _).trans (hπι x)⟩⟩
  have := congrArg (ι.val.app (op W)) ((key a.1).symm.trans (h.trans (key b.1)))
  rw [hιπ, hιπ] at this
  exact a.2.symm.trans ((congrArg ofUnitSec this).trans b.2)

/-- **A module isomorphic to the image of an idempotent global section acting on `O` is freely
generated over the corners by one section.** -/
theorem exists_gen_of_iso_splitObj {G : Mod Y.O} (s : GlobalSection Y) (hs : s * s = s)
    (ψ : G ≅ splitObj (C := Mod Y.O) (smulHom s (SheafOfModules.unit _))) (T : Y.C) :
    ∃ t : G.val.obj (op T), ∀ ⦃W : Y.C⦄ (g : W ⟶ T),
      Function.Bijective fun c : {a : (Y.O.obj.obj (op W) : Type u) // s.val (op W) * a = a} =>
        ringSec c.1 • (G.val.map g.op t : G.val.obj (op W)) := by
  let p := smulHom s (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  have hp : p ≫ p = p := (smulHom_comp _ _ _).trans (congrArg (smulHom · _) hs)
  refine ⟨ψ.inv.val.app (op T) ((splitπ hp).val.app (op T) (unitSec 1)), fun W g ↦ ?_⟩
  have hi : Function.Bijective (ψ.inv.val.app (op W)) := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op W)).map ψ.inv)
  refine (congrArg Function.Bijective (funext fun c ↦ ?_)).mpr
    (hi.comp (bijective_smul_splitπ s hp T g))
  exact ((congrArg (ringSec c.1 • ·)
    (PresheafOfModules.naturality_apply ψ.inv.val g.op _).symm).trans
    ((ψ.inv.val.app (op W)).hom.map_smul _ _).symm)

end Gen

end AlgebraicGeometry.RingedSite.InvertibleDerived

end
