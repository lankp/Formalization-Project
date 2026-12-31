/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Coherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Mathlib.CategoryTheory.Sites.Spaces
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Coherent sheaves of modules

A sheaf of modules on a ringed space is coherent if it is of finite type and the relations among
finitely many sections over an open subset are of finite type.

## Main definitions

* `SheafOfModules.IsCoherent`: a sheaf of modules on a ringed space is coherent.
* `DCAG.SheafOfModules.coherentModules`: the coherent sheaves of modules, as an `ObjectProperty`.
* `DCAG.SheafOfModules.freeGeneratingSections`, `DCAG.SheafOfModules.zeroGeneratingSections`: the
  basis of a free sheaf of modules, and the empty family, as generating sections.
* `DCAG.SheafOfModules.bindLocalGeneratorsData`: local generators of the restrictions of a sheaf of
  modules to the members of a covering give local generators of the sheaf.

## Main results

* `DCAG.SheafOfModules.over_epi`, `DCAG.SheafOfModules.over_mono`: restriction to an object of the
  site preserves epimorphisms and monomorphisms.
* `DCAG.SheafOfModules.isFiniteType_of_epi'`, `DCAG.SheafOfModules.isFiniteType_free`,
  `DCAG.SheafOfModules.isFiniteType_of_isZero`: quotients of sheaves of finite type, finite free
  sheaves and zero sheaves are of finite type.
* `DCAG.SheafOfModules.isFiniteType_of_coversTop`: being of finite type is local.
* `DCAG.SheafOfModules.isCoherent_of_mono`: a subsheaf of finite type of a coherent sheaf of modules
  is coherent.

## Implementation notes

* The structure sheaf need not be commutative.
* The second condition of coherence is stated for morphisms `free I ⟶ M.over U` with `I` finite.  By
  `SheafOfModules.freeHomEquiv` they are the finite families of sections of `M` over `U`.

## References

* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace SheafOfModules ZeroObject

universe u

namespace DCAG.SheafOfModules

section Site

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- Restriction to an object of the site preserves monomorphisms. -/
theorem over_mono {M N : SheafOfModules.{u} R} (p : M ⟶ N) [Mono p] (U : C) :
    Mono (p.over U) :=
  (SheafOfModules.forget (R.over U)).mono_of_mono_map (f := p.over U)
    (PresheafOfModules.mono_of_injective fun _ ↦
      PresheafOfModules.injective_of_mono ((SheafOfModules.forget R).map p) _)

/-- Restriction to an object of the site preserves epimorphisms. -/
theorem over_epi [HasBinaryProducts C] {M N : SheafOfModules.{u} R} (p : M ⟶ N) [Epi p] (U : C) :
    Epi (p.over U) := by
  have h : (SheafOfModules.pushforward.{u} (𝟙 (R.over U))).PreservesEpimorphisms := by
    have : PreservesColimitsOfShape WalkingSpan
        (SheafOfModules.pushforward.{u} (𝟙 (R.over U))) := inferInstance
    infer_instance
  exact h.preserves p

section FiniteTypeClosure

variable [HasBinaryProducts C]
  [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A quotient of a sheaf of modules of finite type is of finite type. -/
theorem isFiniteType_of_epi' {M N : SheafOfModules.{u} R} (p : M ⟶ N)
    [M.IsFiniteType] [Epi p] : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have he : ∀ i, Epi (p.over (σ.X i)) := fun i ↦ over_epi p (σ.X i)
  have hfin : ∀ i, (σ.generators i).IsFiniteType := fun i ↦ hσ.isFiniteType i
  exact { exists_localGeneratorsData :=
    ⟨{ I := σ.I, X := σ.X, coversTop := σ.coversTop,
       generators := fun i ↦ (σ.generators i).ofEpi (p.over (σ.X i)) },
     { isFiniteType := fun i ↦ inferInstance }⟩ }

/-- Being of finite type is invariant under isomorphism. -/
theorem isFiniteType_of_iso {M N : SheafOfModules.{u} R} (e : M ≅ N) [M.IsFiniteType] :
    N.IsFiniteType :=
  isFiniteType_of_epi' e.hom

end FiniteTypeClosure

section Free

variable [HasBinaryProducts C]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules generated by finitely many global sections is of finite type. -/
theorem isFiniteType_of_generatingSections {M : SheafOfModules.{u} R}
    (G : M.GeneratingSections) [G.IsFiniteType] : M.IsFiniteType :=
  { exists_localGeneratorsData := ⟨G.localGeneratorsData,
      { isFiniteType := fun _ ↦ ⟨inferInstanceAs (Finite G.I)⟩ }⟩ }

/-- The standard basis of a free sheaf of modules, as a family of generating sections. -/
noncomputable def freeGeneratingSections (I : Type u) :
    (free I : SheafOfModules.{u} R).GeneratingSections where
  I := I
  s := (free I : SheafOfModules.{u} R).freeHomEquiv (𝟙 _)
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance

/-- The standard generating sections of a free sheaf of modules on a finite type are finite. -/
instance (I : Type u) [Finite I] : (freeGeneratingSections (R := R) I).IsFiniteType where
  finite := inferInstanceAs (Finite I)

/-- A finite free sheaf of modules is of finite type. -/
instance isFiniteType_free (I : Type u) [Finite I] :
    (free I : SheafOfModules.{u} R).IsFiniteType :=
  isFiniteType_of_generatingSections (freeGeneratingSections I)

/-- The empty family generates a zero sheaf of modules. -/
noncomputable def zeroGeneratingSections {M : SheafOfModules.{u} R} (hM : IsZero M) :
    M.GeneratingSections where
  I := PEmpty.{u + 1}
  s := fun x ↦ x.elim
  epi := ⟨fun g h _ ↦ hM.eq_of_src g h⟩

/-- The empty family of generating sections of a zero sheaf of modules is finite. -/
instance {M : SheafOfModules.{u} R} (hM : IsZero M) :
    (zeroGeneratingSections hM).IsFiniteType where
  finite := inferInstanceAs (Finite PEmpty.{u + 1})

/-- A zero sheaf of modules is of finite type. -/
theorem isFiniteType_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) : M.IsFiniteType :=
  isFiniteType_of_generatingSections (zeroGeneratingSections hM)

end Free

section Locality

variable [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (Y : C) (Z : Over Y), HasSheafify ((J.over Y).over Z) AddCommGrpCat.{u}]
  [∀ (Y : C) (Z : Over Y), ((J.over Y).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Local generators of the restrictions of `M` to the members `Xc i` of a covering give local
generators of `M`.  Those indexed by `⟨i, j⟩` are the ones of `D i` at `j`, carried from the
iterated slice to the slice over `((D i).X j).left`. -/
noncomputable def bindLocalGeneratorsData (M : SheafOfModules.{u} R) {I : Type u}
    (Xc : I → C) (hX : J.CoversTop Xc)
    (D : Π i, (M.over (Xc i)).LocalGeneratorsData) :
    M.LocalGeneratorsData where
  I := (i : I) × (D i).I
  X ij := ((D ij.1).X ij.2).left
  coversTop := hX.over (fun i ↦ (D i).coversTop)
  generators i :=
    letI e := pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv ((D i.1).X i.2))
      (S := (R.over _).over _) (R := R.over _) (𝟙 _) (𝟙 _)
      (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)
    (((D i.1).generators i.2).map e.inverse (.refl _)).ofEpi
      (e.fullyFaithfulFunctor.preimageIso
        (by exact e.counitIso.app ((M.over (Xc i.1)).over ((D i.1).X i.2)))).hom

/-- The local generators `bindLocalGeneratorsData` are finite if those of each `D i` are. -/
instance bindLocalGeneratorsData_isFiniteType (M : SheafOfModules.{u} R) {I : Type u}
    (Xc : I → C) (hX : J.CoversTop Xc)
    (D : Π i, (M.over (Xc i)).LocalGeneratorsData) [hD : ∀ i, (D i).IsFiniteType] :
    (bindLocalGeneratorsData M Xc hX D).IsFiniteType where
  isFiniteType i := by
    have := (hD i.1).isFiniteType i.2
    exact ⟨inferInstanceAs (Finite ((D i.1).generators i.2).I)⟩

/-- Being of finite type is local: if the restrictions of `M` to the members of a covering are of
finite type, then so is `M`. -/
theorem isFiniteType_of_coversTop (M : SheafOfModules.{u} R) {I : Type u}
    (Xc : I → C) (hX : J.CoversTop Xc) [∀ i, (M.over (Xc i)).IsFiniteType] :
    M.IsFiniteType := by
  choose D hD using fun i ↦ SheafOfModules.IsFiniteType.exists_localGeneratorsData (M.over (Xc i))
  exact { exists_localGeneratorsData :=
    ⟨bindLocalGeneratorsData M Xc hX D, bindLocalGeneratorsData_isFiniteType M Xc hX D⟩ }

end Locality

end Site

section RingedSpace

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A sheaf of modules `M` on a ringed space is coherent if it is of finite type and, for every open
`U` and every finite `I`, the kernel of every morphism `free I ⟶ M|_U`, that is, of every finite
family of sections of `M` over `U`, is of finite type. -/
@[stacks 01BV "the coherence predicate", ega "0 5.3.1"]
class _root_.SheafOfModules.IsCoherent (M : SheafOfModules.{u} R) : Prop where
  /-- A coherent sheaf of modules is of finite type. -/
  isFiniteType : M.IsFiniteType
  /-- The kernel of a morphism from a finite free sheaf of modules over an open to `M` is of finite
  type. -/
  kernel_isFiniteType : ∀ (U : Opens X) (I : Type u) (_ : Finite I)
    (φ : (free I : SheafOfModules (R.over U)) ⟶ M.over U), (kernel φ).IsFiniteType

attribute [instance] IsCoherent.isFiniteType

/-- The coherent sheaves of modules, as a property of objects. -/
abbrev coherentModules (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    ObjectProperty (SheafOfModules.{u} R) :=
  fun M ↦ IsCoherent M

/-- Let `ι : N ⟶ M` be a monomorphism and `φ` a morphism from a free sheaf of modules to `N|_U`.  If
the kernel of `φ ≫ ι|_U` is of finite type, then so is that of `φ`. -/
theorem isFiniteType_kernel_of_mono {M N : SheafOfModules.{u} R} (ι : N ⟶ M) [Mono ι]
    (U : Opens X) {I : Type u} (φ : (free I : SheafOfModules.{u} (R.over U)) ⟶ N.over U)
    (h : (kernel (φ ≫ ι.over U)).IsFiniteType) : (kernel φ).IsFiniteType :=
  have : Mono (ι.over U) := over_mono ι U
  isFiniteType_of_iso.{u} (M := kernel (φ ≫ ι.over U)) (N := kernel φ)
    (kernelCompMono φ (ι.over U))

/-- A subsheaf of finite type of a coherent sheaf of modules is coherent. -/
@[stacks 01BY "(1)"]
theorem isCoherent_of_mono {M N : SheafOfModules.{u} R} (ι : N ⟶ M) [Mono ι]
    [IsCoherent M] [N.IsFiniteType] : IsCoherent N where
  isFiniteType := inferInstance
  kernel_isFiniteType U I hI φ :=
    isFiniteType_kernel_of_mono ι U φ (IsCoherent.kernel_isFiniteType U I hI (φ ≫ ι.over U))

/-- A zero sheaf of modules is coherent. -/
theorem isCoherent_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) : IsCoherent M where
  isFiniteType := isFiniteType_of_isZero.{u} (M := M) hM
  kernel_isFiniteType U I hI φ := by
    rw [((pushforward.{u} (𝟙 (R.over U))).map_isZero hM).eq_zero_of_tgt φ]
    exact isFiniteType_of_iso.{u} (M := (free I : SheafOfModules.{u} (R.over U)))
      (N := kernel (0 : (free I : SheafOfModules.{u} (R.over U)) ⟶ M.over U))
      kernelZeroIsoSource.symm

/-- The coherent sheaves of modules contain a zero object. -/
instance coherentModules_containsZero : (coherentModules R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isCoherent_of_isZero (isZero_zero _)⟩

/-- Coherence of sheaves of modules is invariant under isomorphism. -/
instance coherentModules_isClosedUnderIsomorphisms :
    (coherentModules R).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM :=
    have : IsCoherent M := hM
    have _hft : N.IsFiniteType := isFiniteType_of_iso.{u} (M := M) (N := N) e
    isCoherent_of_mono (M := M) (N := N) e.inv

end RingedSpace

end DCAG.SheafOfModules
