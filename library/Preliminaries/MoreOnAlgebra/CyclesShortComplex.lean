/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/CyclesShortComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The short complex of cycles of a complex, and acyclicity of its image under a functor

For a homological complex `K` and indices `i`, `j` the short complex is `Z^i(K) ⟶ K^i ⟶ Z^j(K)`, by
the inclusion of the cycles and the differential.  It is short exact if `j` follows `i` and `K` is
exact in degree `j`.  A functor that keeps all of them short exact carries `K` to an acyclic
complex.

## Main definitions

* `HomologicalComplex.cyclesShortComplex`: the short complex `Z^i(K) ⟶ K^i ⟶ Z^j(K)`.

## Main results

* `HomologicalComplex.cyclesShortComplex_shortExact`: it is short exact when `c.Rel i j` and
  `K` is exact in degree `j`.
* `CochainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact`: if `F` carries every one
  of those short complexes of a cochain complex `K` to a short exact sequence, then the
  degreewise image `F(K)` is acyclic.
* `ChainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact`: the same statement for an
  `ℕ`-indexed chain complex, where only the sequences at the index pairs `(n + 1, n)` are
  available and degree `0` has to be treated apart.
* `CategoryTheory.ShortComplex.exact_of_epi_of_isKernel`: the exactness criterion the last
  proof runs on — a short complex is exact as soon as its first map factors as an epimorphism
  followed by a kernel of its second map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A short complex is exact as soon as its first map factors as an epimorphism followed by a
kernel of its second map.  This is the form in which a spliced complex is exact: at each
degree the incoming differential factors through the cycles, surjectively, and the cycles are
the kernel of the outgoing differential. -/
lemma exact_of_epi_of_isKernel {S : ShortComplex C} {A : C}
    (e : S.X₁ ⟶ A) (k : A ⟶ S.X₂) (he : Epi e) (hek : e ≫ k = S.f)
    (w : k ≫ S.g = 0) (hk : IsLimit (KernelFork.ofι k w)) : S.Exact := by
  have := he
  have hkmono : Mono k := mono_of_isLimit_fork hk
  have hti : S.liftCycles k w ≫ S.iCycles = k := S.liftCycles_i k w
  have hsk : hk.lift (KernelFork.ofι S.iCycles S.iCycles_g) ≫ k = S.iCycles :=
    Fork.IsLimit.lift_ι hk
  have hiso : IsIso (S.liftCycles k w) :=
    ⟨hk.lift (KernelFork.ofι S.iCycles S.iCycles_g),
      by rw [← cancel_mono k, Category.assoc, hsk, hti, Category.id_comp],
      by rw [← cancel_mono S.iCycles, Category.assoc, hti, hsk, Category.id_comp]⟩
  rw [S.exact_iff_epi_toCycles]
  have h : S.toCycles = e ≫ S.liftCycles k w := by
    rw [← cancel_mono S.iCycles, Category.assoc, hti, S.toCycles_i, hek]
  rw [h]
  exact epi_comp _ _

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- The short complex of cycles `Z^i(K) ⟶ K^i ⟶ Z^j(K)` of a homological complex: the
inclusion of the cycles in degree `i`, followed by the map to the cycles in degree `j` induced
by the differential `K^i ⟶ K^j`. -/
@[simps]
def cyclesShortComplex (K : HomologicalComplex C c) (i j : ι) : ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (K.toCycles i j) (by
    rw [← cancel_mono (K.iCycles j), Category.assoc, HomologicalComplex.toCycles_i,
      HomologicalComplex.iCycles_d, zero_comp])

/-- The map to the cycles induced by a differential is an epimorphism exactly where the
complex is exact.  The homology in degree `j` is the cokernel of `K.toCycles i j`, so it
vanishes if and only if that map is an epimorphism; this is the direction that is used. -/
lemma epi_toCycles_of_exactAt (K : HomologicalComplex C c) {i j : ι} (hij : c.Rel i j)
    (h : K.ExactAt j) : Epi (K.toCycles i j) :=
  Preadditive.epi_of_isZero_cokernel' _ (K.homologyIsCokernel i j (c.prev_eq' hij))
    h.isZero_homology

/-- The cycles sequence of a complex that is exact in degree `j` is short exact.  Its first
map is a monomorphism because the cycles are a kernel, its second is an epimorphism by
exactness in degree `j`, and it is exact in the middle because the cycles in degree `i` are the
kernel of the differential `K^i ⟶ K^j`, hence of the map to the cycles in degree `j`. -/
lemma cyclesShortComplex_shortExact (K : HomologicalComplex C c) {i j : ι} (hij : c.Rel i j)
    (h : K.ExactAt j) : (cyclesShortComplex K i j).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (isKernelOfComp (f := K.toCycles i j) (K.iCycles j) (K.d i j)
      (K.cyclesIsKernel i j (c.next_eq' hij)) (cyclesShortComplex K i j).zero
      (K.toCycles_i i j))
  mono_f := inferInstanceAs (Mono (K.iCycles i))
  epi_g := epi_toCycles_of_exactAt K hij h

/-- The differential of the image complex factors through the images of the cycles maps. -/
private theorem map_d_eq_map_toCycles_comp_map_iCycles {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) (p q : ι) :
    ((F.mapHomologicalComplex c).obj K).d p q = F.map (K.toCycles p q) ≫ F.map (K.iCycles q) := by
  rw [Functor.mapHomologicalComplex_obj_d, ← F.map_comp, toCycles_i]

/-- If `F` keeps the cycles sequences at `(i, j)` and `(j, k)` short exact, and `F(Z^k(K)) ⟶ F(K^k)`
is a monomorphism, then `F(K^i) ⟶ F(K^j) ⟶ F(K^k)` is exact. -/
private theorem exact_sc'_map_of_cyclesShortExact {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) {i j k : ι}
    (hk : Mono (F.map (K.iCycles k)))
    (h₁ : ((cyclesShortComplex K i j).map F).ShortExact)
    (h₂ : ((cyclesShortComplex K j k).map F).ShortExact) :
    (((F.mapHomologicalComplex c).obj K).sc' i j k).Exact :=
  ShortComplex.exact_of_epi_of_isKernel (F.map (K.toCycles i j)) (F.map (K.iCycles j))
    h₁.epi_g (map_d_eq_map_toCycles_comp_map_iCycles F K i j).symm
    (by
      change F.map (K.iCycles j) ≫ ((F.mapHomologicalComplex c).obj K).d j k = 0
      rw [Functor.mapHomologicalComplex_obj_d, ← F.map_comp, iCycles_d, F.map_zero])
    (isKernelCompMono (hg := hk) h₂.fIsKernel (F.map (K.iCycles k))
      (map_d_eq_map_toCycles_comp_map_iCycles F K j k))

end HomologicalComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type*} [Category* D] [Abelian D]

/-- A functor which keeps the cycles sequences of a cochain complex short exact carries it to
an acyclic complex. -/
theorem acyclic_mapHomologicalComplex_of_cyclesShortExact
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℤ)
    (h : ∀ i j : ℤ, (ComplexShape.up ℤ).Rel i j →
      ((HomologicalComplex.cyclesShortComplex K i j).map F).ShortExact) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1)
    ((ComplexShape.up ℤ).prev_eq' (by simp)) ((ComplexShape.up ℤ).next_eq' rfl)]
  exact HomologicalComplex.exact_sc'_map_of_cyclesShortExact F K
    (h (n + 1) (n + 2) (by change n + 1 + 1 = n + 2; lia)).mono_f (h (n - 1) n (by simp))
    (h n (n + 1) rfl)

end CochainComplex

end
