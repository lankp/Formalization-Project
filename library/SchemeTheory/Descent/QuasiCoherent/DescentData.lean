/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/DescentData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.Tags.StacksAttribute

/-!
# Descent data for quasi-coherent sheaves

For a family of morphisms of schemes with common target, a descent datum consists of a
quasicoherent sheaf on each source and compatible identifications after pullback.  Morphisms are
families of morphisms of sheaves commuting with these identifications.  A morphism of families
with fixed target pulls such a datum back, and every quasicoherent module on the target carries a
canonical datum, obtained by pulling back the trivial datum on the singleton identity family.  A
datum is *effective* when it is isomorphic to a canonical one.

## Main definitions

* `AlgebraicGeometry.modulePullbackPseudofunctor` is the contravariant pseudofunctor of sheaves
  of modules on schemes.
* `AlgebraicGeometry.QuasicoherentDescentData` is the category of descent data whose component
  sheaves are quasicoherent.
* `AlgebraicGeometry.QuasicoherentDescentData.pullFunctor` is the pullback functor on
  quasicoherent descent data.
* `AlgebraicGeometry.canonicalDescentFunctor` sends a quasicoherent module to its canonical
  descent datum.
* `AlgebraicGeometry.QuasicoherentDescentData.IsEffective` says that a datum is isomorphic to a
  canonical one.

## Main results

* `AlgebraicGeometry.QuasicoherentDescentData.pullFunctor_comp_ι` identifies the underlying
  functor of `pullFunctor` with the usual pullback functor on descent data.
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_iff_exists_iso` unfolds effectivity
  into the existence of a quasicoherent module `M` on the target with isomorphisms
  `(f i)^* M ≅ F_i` compatible with the transitions.

## Implementation notes

The underlying descent datum is Mathlib's invariant `Pseudofunctor.DescentData`: its transition
isomorphisms are available over every common pullback.  After choosing binary and triple fibre
products, `Pseudofunctor.DescentData'.descentDataEquivalence` identifies this category with the
source's presentation by transition isomorphisms on binary fibre products satisfying the cocycle
condition on triple fibre products.  Both functors in this equivalence preserve the component
sheaves, so they identify the full subcategories on quasicoherent components and their morphisms.
We use the invariant side to avoid choices of fibre products and retain its existing API.

Quasicoherence of the components of a pullback is Stacks 01BG, in the scheme-level form
`DCAG.Modules.isQuasicoherent_pullback`.  Functoriality is retained by defining the whole
canonical-descent functor, rather than only its value on an object.  The trivial datum is its
specialization to the singleton family consisting of the identity; its component is naturally
isomorphic to the original module via the unit comparison of the pullback pseudofunctor, and its
transitions are identities by `trivialDescentData_hom_self`.  The morphism from an arbitrary
family to this singleton family pulls the trivial datum back to the canonical one, which is
`pullTrivialDescentIso`.  Effectivity is membership in the essential image of the canonical
descent functor, which is precisely the existence of a quasicoherent module together with an
isomorphism from its canonical datum; its essential-image API supplies witnesses, their
isomorphisms, and invariance under isomorphism directly.

## References

* [Stacks Project, Tag 023B](https://stacks.math.columbia.edu/tag/023B)
* [Stacks Project, Tag 023C](https://stacks.math.columbia.edu/tag/023C)
* [Stacks Project, Tag 023D](https://stacks.math.columbia.edu/tag/023D)
* [Stacks Project, Tag 03O7](https://stacks.math.columbia.edu/tag/03O7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory

universe w' w v u

namespace AlgebraicGeometry

/-- The contravariant pseudofunctor sending a scheme to its category of sheaves of modules and a
morphism of schemes to pullback. -/
@[implicit_reducible]
noncomputable def modulePullbackPseudofunctor :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

/-- Descent data for quasicoherent sheaves relative to a family `f i : X i ⟶ S`.

The underlying descent datum supplies the transition isomorphisms and their cocycle condition.
Morphisms in this full subcategory are componentwise morphisms commuting with every transition
isomorphism.  For chosen binary and triple fibre products,
`Pseudofunctor.DescentData'.descentDataEquivalence` is component-preserving and identifies this
with the full subcategory of the source's fibre-product presentation on quasicoherent objects. -/
@[stacks 023B]
abbrev QuasicoherentDescentData {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) :=
  (show ObjectProperty (modulePullbackPseudofunctor.DescentData f) from
    fun D => ∀ i, (D.obj i).IsQuasicoherent).FullSubcategory

namespace QuasicoherentDescentData

variable {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- The quasicoherent sheaf at one member of the family. -/
abbrev component (D : QuasicoherentDescentData f) (i : I) : (X i).Modules := D.obj.obj i

instance (D : QuasicoherentDescentData f) (i : I) : (D.component i).IsQuasicoherent :=
  D.property i

section Pull

variable {U V : Scheme.{u}} {𝒰 : PreZeroHypercover.{w} U} {𝒱 : PreZeroHypercover.{w'} V}
  {g : U ⟶ V}

/-- Pullback along a morphism of families defines a functor on quasicoherent descent data.

Its underlying functor is `Pseudofunctor.DescentData.pullFunctor`; quasicoherence of its
components follows from preservation of quasicoherence by pullback. -/
@[stacks 023C "part (2), the pullback functor"]
noncomputable def pullFunctor (Φ : 𝒰.HomOver 𝒱 g) :
    QuasicoherentDescentData 𝒱.f ⥤ QuasicoherentDescentData 𝒰.f :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙
      Pseudofunctor.DescentData.pullFunctor modulePullbackPseudofunctor
        (f := 𝒱.f) (p := g) (f' := 𝒰.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀)
    fun D i ↦ DCAG.Modules.isQuasicoherent_pullback (Φ.h₀ i) _ (D.property (Φ.s₀ i))

/-- After forgetting quasicoherence, `pullFunctor` is exactly the usual pullback functor on
descent data.  Thus its objects have components `g_i^* F_{α(i)}` and the pulled-back transition
isomorphisms, and its action on morphisms is componentwise pullback. -/
@[stacks 023C "part (1), the pulled-back descent datum"]
theorem pullFunctor_comp_ι (Φ : 𝒰.HomOver 𝒱 g) :
    pullFunctor Φ ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙
        Pseudofunctor.DescentData.pullFunctor modulePullbackPseudofunctor
          (f := 𝒱.f) (p := g) (f' := 𝒰.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀ :=
  CategoryTheory.Functor.ext fun _ ↦ rfl

end Pull

end QuasicoherentDescentData

/-- The functor sending a quasicoherent module on `S` to its canonical descent datum relative to
the family `f i : X i ⟶ S`. -/
@[stacks 023D "part (2)", implicit_reducible, simps! obj_obj_obj map_hom_hom]
noncomputable def canonicalDescentFunctor {I : Type v} {S : Scheme.{u}}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S) :
    Functor (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory
      (QuasicoherentDescentData f) :=
  ObjectProperty.lift
    (show ObjectProperty (modulePullbackPseudofunctor.DescentData f) from
      fun D ↦ ∀ i, (D.obj i).IsQuasicoherent)
    ((SheafOfModules.isQuasicoherent S.ringCatSheaf).ι ⋙
      modulePullbackPseudofunctor.toDescentData f)
    fun M i ↦ DCAG.Modules.isQuasicoherent_pullback (f i) M.obj M.property

/-- Forgetting quasicoherence identifies the canonical functor with the pseudofunctor's
canonical descent functor. -/
theorem canonicalDescentFunctor_comp_ι {I : Type v} {S : Scheme.{u}}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S) :
    canonicalDescentFunctor f ⋙ ObjectProperty.ι _ =
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι ⋙
        modulePullbackPseudofunctor.toDescentData f := rfl

attribute [local implicit_reducible] PreZeroHypercover.singleton in
/-- The canonical morphism from a family to the singleton identity family.

This is `AlgebraicGeometry.QuasicoherentDescentData.toSingletonFamily` at `g = 𝟙 S`
without that definition's `Small.{u}` hypothesis on the index, which the one-element
family of a given morphism does not need. -/
@[implicit_reducible]
def toTrivialFamily {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S) :
    𝒰.HomOver (PreZeroHypercover.singleton.{0} (𝟙 S)) (𝟙 S) where
  s₀ _ := PUnit.unit
  h₀ i := 𝒰.f i
  w₀ _ := Category.comp_id _

namespace QuasicoherentDescentData

variable {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- A quasicoherent descent datum is effective if it is isomorphic to the canonical descent
datum of a quasicoherent module on the target. -/
@[stacks 023D "part (3)"]
abbrev IsEffective (D : QuasicoherentDescentData f) : Prop :=
  (canonicalDescentFunctor f).essImage D

end QuasicoherentDescentData

end AlgebraicGeometry
