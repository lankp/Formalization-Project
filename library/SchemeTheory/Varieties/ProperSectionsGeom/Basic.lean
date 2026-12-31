/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSectionsGeom/Connected.lean and
StacksFrontier/AlgebraicGeometry/ProperSectionsGeom/ReducedConnected.lean and
StacksFrontier/AlgebraicGeometry/ProperSectionsGeom/ReducedSections.lean and
StacksFrontier/AlgebraicGeometry/ProperSectionsGeom/Separable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; four files in one, reduced to the
declarations that this library needs; proofs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Tower
public import Preliminaries.CommutativeAlgebra.Separable.TFAE
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Varieties.Geometrically.ConnectedCriterion
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Varieties.ProperGeomConnected.Basic

/-!
# Global functions on a proper scheme over a field

The global functions on a proper scheme over a field `k` are a finite `k`-algebra. If the scheme is
geometrically connected, then they are geometrically irreducible over `k`. If it is also reduced,
then they are a field. If it is geometrically reduced and geometrically connected, then they are
`k`.

## Main results

* `DCAG.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper`: finiteness.
* `DCAG.AlgebraicGeometry.ProperSectionsGeom.isGeometricallyIrreducible_globalSections_of_isProper`:
  geometric irreducibility.
* `DCAG.AlgebraicGeometry.ProperSectionsGeom.isField_globalSections_of_geometricallyConnected`: the
  global functions are a field if the scheme is reduced and geometrically connected.
* `DCAG.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper`: the isomorphism from
  `k`.

## References

* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.ProperSectionsGeom

/-- An integral algebra over a field has irreducible spectrum if its spectrum is connected. -/
theorem irreducibleSpace_primeSpectrum_of_isIntegral (K R : Type u) [Field K] [CommRing R]
    [Algebra K R] [Algebra.IsIntegral K R] [ConnectedSpace (PrimeSpectrum R)] :
    IrreducibleSpace (PrimeSpectrum R) :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  have : Subsingleton (PrimeSpectrum R) :=
    DCAG.RingTheory.IntegralOverField.subsingleton_primeSpectrum (K := K)
      fun _ ↦ PrimeSpectrum.preconnectedSpace_iff_isIdempotentElem.mp inferInstance _
  ⟨inferInstance⟩

/-- An algebraic field extension that is separable by `Algebra.IsSeparableExtension`, the notion for
arbitrary extensions ([Stacks, Tag 030O]), is separable by `Algebra.IsSeparable`. -/
theorem isSeparable_of_isSeparableExtension_of_isAlgebraic (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra.IsSeparableExtension k K] :
    Algebra.IsSeparable k K := by
  refine ⟨fun x ↦ ?_⟩
  have : FiniteDimensional k (IntermediateField.adjoin k {x}) :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  have : Algebra.IsSeparable k (IntermediateField.adjoin k {x}) :=
    (Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic _ _).2
      ⟨inferInstance, inferInstance⟩
  exact IntermediateField.isSeparable_of_mem_isSeparable k K
    (L := IntermediateField.adjoin k {x}) (IntermediateField.mem_adjoin_simple_self k x)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The structure of a `k`-algebra on the global functions of a scheme over `k`. -/
private noncomputable abbrev globalSectionsAlgebra : Algebra k Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra

/-- **[Stacks, Tag 0BUG] (1)** The global functions on a proper scheme over a field `k` are a finite
`k`-module. -/
@[stacks 0BUG "(1)"]
theorem moduleFinite_globalSections_of_isProper [IsProper f] :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    Module.Finite k Γ(X, ⊤) := by
  let := globalSectionsAlgebra k f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := finiteDimensional_cohomologyOverField_of_isProper k f
    (_root_.SheafOfModules.unit X.ringCatSheaf) 0
  let iso := AlgebraicGeometry.cohomologyOverFieldZeroIsoSections k f
    (_root_.SheafOfModules.unit X.ringCatSheaf)
  exact Module.Finite.of_surjective iso.hom.hom (ConcreteCategory.bijective_of_isIso iso.hom).2

/-- The global functions on a proper scheme over a field are integral over the field. -/
private theorem isIntegral_globalSections [IsProper f] :
    letI := globalSectionsAlgebra k f
    Algebra.IsIntegral k Γ(X, ⊤) :=
  letI := globalSectionsAlgebra k f
  ⟨fun x ↦ ProperGeomConnected.isIntegral_toSpecΓ_algebraMap f x⟩

/-- The spectrum of the global functions on a geometrically connected proper scheme over a field is
geometrically connected. -/
private theorem isGeometricallyConnected_globalSections [GeometricallyConnected f] [IsProper f] :
    letI := globalSectionsAlgebra k f
    Algebra.IsGeometricallyConnected k Γ(X, ⊤) := by
  let := globalSectionsAlgebra k f
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : ConnectedSpace (Spec Γ(X, ⊤)) :=
    (ProperGeomConnected.surjective_toSpecΓ f).connectedSpace X.toSpecΓ.continuous
  have hf : X.toSpecΓ ≫ Spec.map (ofHom (algebraMap k Γ(X, ⊤))) = f := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have : GeometricallyConnected (X.toSpecΓ ≫ Spec.map (ofHom (algebraMap k Γ(X, ⊤)))) :=
    hf.symm ▸ ‹_›
  exact (geometricallyConnected_spec_iff k Γ(X, ⊤)).mp
    (geometricallyConnected_of_comp_of_connectedSpace k X.toSpecΓ _)

/-- **[Stacks, Tag 0BUG] (5)** The global functions on a geometrically connected proper scheme over
a field are geometrically irreducible over the field. -/
@[stacks 0BUG "(5)"]
theorem isGeometricallyIrreducible_globalSections_of_isProper
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [GeometricallyConnected f] [IsProper f] :
    letI : Algebra k Γ(X, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    Algebra.IsGeometricallyIrreducible k Γ(X, ⊤) := by
  let := globalSectionsAlgebra k f
  have := isIntegral_globalSections k f
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro k' _ _
  have := (isGeometricallyConnected_globalSections k
    f).connectedSpace_primeSpectrum_tensorProduct k'
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm k k' Γ(X, ⊤)).toRingEquiv).irreducibleSpace_iff.mp
      (irreducibleSpace_primeSpectrum_of_isIntegral k' (k' ⊗[k] Γ(X, ⊤)))

/-- The global functions on a reduced and geometrically connected proper scheme over a field are a
field. -/
theorem isField_globalSections_of_geometricallyConnected
    [GeometricallyConnected f] [IsProper f] [IsReduced X] : IsField Γ(X, ⊤) := by
  let := globalSectionsAlgebra k f
  have := isIntegral_globalSections k f
  have : _root_.IsReduced Γ(X, ⊤) := AlgebraicGeometry.IsReduced.component_reduced ⊤
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    (ProperGeomConnected.surjective_toSpecΓ f).connectedSpace X.toSpecΓ.continuous
  have : IsReduced (Spec Γ(X, ⊤)) := (affine_isReduced_iff _).mpr ‹_›
  have : IrreducibleSpace (Spec Γ(X, ⊤)) :=
    irreducibleSpace_primeSpectrum_of_isIntegral k Γ(X, ⊤)
  have : IsDomain Γ(X, ⊤) :=
    (affine_isIntegral_iff _).mp (isIntegral_of_irreducibleSpace_of_isReduced _)
  exact isField_of_isIntegral_of_isField' (R := k) (Field.toIsField k)

/-- Let `X` be a scheme over a field `k` and `x` a point. The image of `c ∈ k` in the stalk
`𝒪_{X,x}` is the germ at `x` of the image of `c` in `Γ(X, 𝒪_X)`. -/
theorem algebraMap_stalk_apply (x : X) :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    letI : Algebra k (X.presheaf.stalk x) :=
      letI : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
        StructureSheaf.stalkAlgebra k (f.base x)
      ((f.stalkMap x).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
    ∀ c : k, algebraMap k (X.presheaf.stalk x) c
      = X.presheaf.germ ⊤ x trivial (algebraMap k Γ(X, ⊤) c) := by
  intro c
  change (f.stalkMap x) (StructureSheaf.toStalk k (f.base x) c) = _
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.germ_stalkMap f (⊤ : (Spec (.of k)).Opens) x trivial)
    ((Scheme.ΓSpecIso (.of k)).inv c)

/-- Let `X` be a geometrically reduced scheme over a field `k` and `x` a point. If the germ map
`Γ(X, 𝒪_X) → 𝒪_{X,x}` is injective, then `Γ(X, 𝒪_X)` is geometrically reduced over `k`. -/
theorem isGeometricallyReduced_globalSections_of_injective_germ
    [GeometricallyReduced f] (x : X)
    (hinj : Function.Injective (X.presheaf.germ (⊤ : X.Opens) x trivial).hom) :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    Algebra.IsGeometricallyReduced k Γ(X, ⊤) := by
  let algΓ : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  let algS : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
    StructureSheaf.stalkAlgebra k (f.base x)
  let algSt : Algebra k (X.presheaf.stalk x) :=
    ((f.stalkMap x).hom.comp
      (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
  have hgeomStalk : Algebra.IsGeometricallyReduced k (X.presheaf.stalk x) :=
    (isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk f x).mp
      ((geometricallyReduced_iff_forall_isGeometricallyReducedAt f).mp inferInstance x)
  let germAlgHom : Γ(X, ⊤) →ₐ[k] X.presheaf.stalk x :=
    { (X.presheaf.germ ⊤ x trivial).hom with
      commutes' := fun c ↦ (algebraMap_stalk_apply k f x c).symm }
  exact Algebra.IsGeometricallyReduced.of_injective germAlgHom hinj

/-- **[Stacks, Tag 0BUG] (7)** The global functions on a geometrically reduced and geometrically
connected proper scheme over a field `k` are `k`. -/
@[stacks 0BUG "(7)"]
theorem isIso_globalSections_of_isProper
    [GeometricallyReduced f] [GeometricallyConnected f] [IsProper f] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
  have hXred : IsReduced X := self_of_isIntegral_of_geometrically (P := IsReduced)
    (inferInstance : GeometricallyReduced f).geometrically_isReduced
  let alg : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have := isIntegral_globalSections k f
  let fieldΓ : Field Γ(X, ⊤) :=
    (isField_globalSections_of_geometricallyConnected k f).toField
  have halg : Algebra.IsAlgebraic k Γ(X, ⊤) := Algebra.IsIntegral.isAlgebraic
  have hpi : IsPurelyInseparable k Γ(X, ⊤) :=
    (separableClosure.eq_bot_iff (F := k) (E := Γ(X, ⊤))).1
      ((separableClosure.eq_bot_iff_geometricallyIrreducible k Γ(X, ⊤)).2
        (isGeometricallyIrreducible_globalSections_of_isProper k f))
  have hsep : Algebra.IsSeparable k Γ(X, ⊤) := by
    obtain ⟨x⟩ := (GeometricallyConnected.connectedSpace_of_subsingleton f).toNonempty
    have hsepExt : Algebra.IsSeparableExtension k Γ(X, ⊤) :=
      ((Algebra.isSeparableExtension_tfae k Γ(X, ⊤) (ringExpChar k)).out 4 1).mp
        (isGeometricallyReduced_globalSections_of_injective_germ k f x
          (X.presheaf.germ ⊤ x trivial).hom.injective)
    exact isSeparable_of_isSeparableExtension_of_isAlgebraic k Γ(X, ⊤)
  exact (ConcreteCategory.isIso_iff_bijective
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)).mpr
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k Γ(X, ⊤))

end DCAG.AlgebraicGeometry.ProperSectionsGeom
