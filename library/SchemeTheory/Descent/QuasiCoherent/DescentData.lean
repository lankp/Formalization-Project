/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/DescentData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Descent data for quasi-coherent sheaves

A descent datum for a family of morphisms of schemes `X i ⟶ S` is a quasi-coherent sheaf on each
`X i` with identifications of their pullbacks to every scheme over two members, satisfying the
cocycle condition.  A morphism of families pulls a datum back, and a quasi-coherent module on `S`
has a canonical datum.  A datum is effective if it is isomorphic to a canonical one.

## Main definitions

* `AlgebraicGeometry.modulePullbackPseudofunctor`: the pseudofunctor of sheaves of modules on
  schemes.
* `AlgebraicGeometry.QuasicoherentDescentData`: the category of descent data with quasi-coherent
  components.
* `AlgebraicGeometry.QuasicoherentDescentData.pullFunctor`: the pullback of descent data.
* `AlgebraicGeometry.canonicalDescentFunctor`: the canonical datum of a quasi-coherent module.
* `AlgebraicGeometry.QuasicoherentDescentData.IsEffective`: effectivity.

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

/-- The category of descent data for quasi-coherent sheaves relative to a family `f i : X i ⟶ S`:
the full subcategory of the descent data for sheaves of modules on those with quasi-coherent
components. -/
@[stacks 023B]
abbrev QuasicoherentDescentData {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) :=
  (show ObjectProperty (modulePullbackPseudofunctor.DescentData f) from
    fun D ↦ ∀ i, (D.obj i).IsQuasicoherent).FullSubcategory

namespace QuasicoherentDescentData

variable {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- The quasicoherent sheaf at one member of the family. -/
abbrev component (D : QuasicoherentDescentData f) (i : I) : (X i).Modules := D.obj.obj i

instance (D : QuasicoherentDescentData f) (i : I) : (D.component i).IsQuasicoherent :=
  D.property i

section Pull

variable {U V : Scheme.{u}} {𝒰 : PreZeroHypercover.{w} U} {𝒱 : PreZeroHypercover.{w'} V}
  {g : U ⟶ V}

/-- The pullback of quasi-coherent descent data along a morphism of families. -/
@[stacks 023C "(2)"]
noncomputable def pullFunctor (Φ : 𝒰.HomOver 𝒱 g) :
    QuasicoherentDescentData 𝒱.f ⥤ QuasicoherentDescentData 𝒰.f :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙
      Pseudofunctor.DescentData.pullFunctor modulePullbackPseudofunctor
        (f := 𝒱.f) (p := g) (f' := 𝒰.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀)
    fun D i ↦ DCAG.Modules.isQuasicoherent_pullback (Φ.h₀ i) _ (D.property (Φ.s₀ i))

/-- The descent datum underlying the pullback of a quasi-coherent descent datum is its pullback
as a descent datum for sheaves of modules. -/
@[stacks 023C "(1)"]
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

/-- The descent datum underlying the canonical descent datum of a quasi-coherent module is the
canonical descent datum of the underlying sheaf of modules. -/
theorem canonicalDescentFunctor_comp_ι {I : Type v} {S : Scheme.{u}}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S) :
    canonicalDescentFunctor f ⋙ ObjectProperty.ι _ =
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι ⋙
        modulePullbackPseudofunctor.toDescentData f := rfl

attribute [local implicit_reducible] PreZeroHypercover.singleton in
/-- The canonical morphism from a family with target `S` to the family consisting of the identity
of `S`. -/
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
