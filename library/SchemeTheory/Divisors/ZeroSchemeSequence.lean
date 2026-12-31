/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.RegularSectionSequence
public import SchemeTheory.Divisors.ZeroSchemeData

/-!
# The two assertions on the sequence of a regular section are equivalent

Let `s` be a regular global section of an invertible module `L` on a scheme `X`, let `f : 𝒪_X ⟶ L`
be multiplication by `s`, let `i : Z(s) ⟶ X` be the zero scheme of `s` and `g : L ⟶ i_* i^* L` the
unit of the adjunction. The morphism `g` is a cokernel of `f` if and only if `0 ⟶ 𝒪_X ⟶ L ⟶ i_* i^*
L ⟶ 0` is short exact ([Stacks, Tag 0C6K]).

## Main results

* `CategoryTheory.ShortComplex.exists_cokernelIso_of_shortExact`: the third term of a short exact
  sequence is the cokernel of its first map, compatibly with the cokernel projection
* `CategoryTheory.ShortComplex.exists_cokernelIso_iff_shortExact`: for a monomorphism `f`, realizing
  `D` as the cokernel of `f` through `g` is the same thing as `0 ⟶ A ⟶ B ⟶ D ⟶ 0` being short exact
* `AlgebraicGeometry.Scheme.Modules.exists_cokernelIso_iff_shortExact_of_mono`
* `AlgebraicGeometry.Scheme.Modules.exists_cokernelIso_iff_shortExact_of_isRegularSection`
* `AlgebraicGeometry.Scheme.Modules.cokernelIso_zeroScheme_iff_shortExact`
* `AlgebraicGeometry.Scheme.Modules.shortExact_of_isRegularSection_zeroScheme`

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The third term of a short exact sequence is the cokernel of its first map, compatibly with the
cokernel projection. -/
theorem exists_cokernelIso_of_shortExact {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (h : f ≫ g = 0) (hS : (ShortComplex.mk f g h).ShortExact) :
    ∃ e : cokernel f ≅ D, cokernel.π f ≫ e.hom = g := by
  refine ⟨IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hS.gIsCokernel, ?_⟩
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hS.gIsCokernel
    WalkingParallelPair.one

/-- For a monomorphism `f`, realizing `D` as the cokernel of `f` through `g` is the same thing as `0
⟶ A ⟶ B ⟶ D ⟶ 0` being short exact. -/
theorem exists_cokernelIso_iff_shortExact {A B D : C} (f : A ⟶ B) (hf : Mono f) (g : B ⟶ D) :
    (∃ e : cokernel f ≅ D, cokernel.π f ≫ e.hom = g) ↔
      ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact :=
  ⟨fun ⟨e, he⟩ => shortExact_of_cokernelIso f hf e he,
    fun ⟨h, hS⟩ => exists_cokernelIso_of_shortExact h hS⟩

end CategoryTheory.ShortComplex

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `i` be the inclusion of the closed subscheme of a quasi-coherent ideal sheaf and `s` a
nonzerodivisor section of a module `L`. The unit `L ⟶ i_* i^* L` realizes `i_* i^* L` as the
cokernel of multiplication by `s` if and only if `0 ⟶ 𝒪_X ⟶ L ⟶ i_* i^* L ⟶ 0` is short exact. -/
theorem exists_cokernelIso_iff_shortExact_of_mono (X : Scheme.{u}) (L : X.Modules)
    (I : X.IdealSheafData) (s : L.sections) (hs : Mono (L.unitHomEquiv.symm s)) :
    (∃ e : cokernel (L.unitHomEquiv.symm s) ≅
        (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj L),
      cokernel.π (L.unitHomEquiv.symm s) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L) ↔
      (let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
       let f : O ⟶ L := L.unitHomEquiv.symm s
       let g : L ⟶ (Scheme.Modules.pushforward I.subschemeι).obj
           ((Scheme.Modules.pullback I.subschemeι).obj L) :=
         (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L
       ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact) :=
  ShortComplex.exists_cokernelIso_iff_shortExact _ hs _

/-- Let `i` be the inclusion of the closed subscheme of a quasi-coherent ideal sheaf and `s` a
regular section of a module `L`. The unit `L ⟶ i_* i^* L` realizes `i_* i^* L` as the cokernel of
multiplication by `s` if and only if `0 ⟶ 𝒪_X ⟶ L ⟶ i_* i^* L ⟶ 0` is short exact. -/
theorem exists_cokernelIso_iff_shortExact_of_isRegularSection (X : Scheme.{u}) (L : X.Modules)
    (I : X.IdealSheafData) (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    (∃ e : cokernel (L.unitHomEquiv.symm s) ≅
        (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj L),
      cokernel.π (L.unitHomEquiv.symm s) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L) ↔
      (let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
       let f : O ⟶ L := L.unitHomEquiv.symm s
       let g : L ⟶ (Scheme.Modules.pushforward I.subschemeι).obj
           ((Scheme.Modules.pullback I.subschemeι).obj L) :=
         (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L
       ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact) :=
  exists_cokernelIso_iff_shortExact_of_mono X L I s hs

/-- Let `s` be a regular section of an invertible module `L` and `i` the inclusion of its zero
scheme. The unit `L ⟶ i_* i^* L` realizes `i_* i^* L` as the cokernel of multiplication by `s` if
and only if `0 ⟶ 𝒪_X ⟶ L ⟶ i_* i^* L ⟶ 0` is short exact. -/
theorem cokernelIso_zeroScheme_iff_shortExact (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    (let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
     ∃ e : cokernel (L.unitHomEquiv.symm s) ≅
         (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj L),
       cokernel.π (L.unitHomEquiv.symm s) ≫ e.hom =
         (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L) ↔
      (let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
       let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
       let f : O ⟶ L := L.unitHomEquiv.symm s
       let g : L ⟶ (Scheme.Modules.pushforward i).obj
           ((Scheme.Modules.pullback i).obj L) :=
         (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L
       ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact) :=
  exists_cokernelIso_iff_shortExact_of_isRegularSection X L
    (zeroScheme X L (s.eval (op ⊤))) s hs

/-- For an invertible module and a regular section, the section followed by restriction to its zero
scheme and pushforward is a short exact sequence, as soon as the unit realizes `i_* i^* L` as the
cokernel ([Stacks, Tag 0C6K]). -/
theorem shortExact_of_isRegularSection_zeroScheme (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
    (hcok : let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
      ∃ e : cokernel (L.unitHomEquiv.symm s) ≅
          (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj L),
        cokernel.π (L.unitHomEquiv.symm s) ≫ e.hom =
          (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L) :
    let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let f : O ⟶ L := L.unitHomEquiv.symm s
    let g : L ⟶ (Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj L) :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L
    ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact :=
  (cokernelIso_zeroScheme_iff_shortExact X L s hs).1 hcok

end AlgebraicGeometry.Scheme.Modules

end
