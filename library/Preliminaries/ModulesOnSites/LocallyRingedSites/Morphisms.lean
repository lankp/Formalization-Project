/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/Morphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Preliminaries.SheavesOfModules.Invertible
public import Preliminaries.ModulesOnSites.RingedTopos
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms of locally ringed topoi and of locally ringed sites

A morphism of ringed topoi `(f, f♯) : (Sh(C), O_C) ⟶ (Sh(D), O_D)` is *locally ringed* when the
square

```
  f⁻¹(O_D^*) ---> O_C^*
      |             |
      v             v
  f⁻¹(O_D)  ---> O_C
```

comparing the inverse image of the units subsheaf of the target with the units subsheaf of the
source is cartesian, the bottom arrow being the structure map on underlying sheaves of sets. A
morphism of ringed sites is locally ringed when the morphism of ringed topoi it induces is. Since
the inclusion of units is a monomorphism, an arrow making the square commute is unique if it
exists.

## References

* [Stacks Project, Tag 04HA](https://stacks.math.columbia.edu/tag/04HA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

universe v u w v' u' w'

namespace AlgebraicGeometry

namespace RingedTopos

/-- Regard the site presenting a ringed topos as a ringed site. -/
abbrev toRingedSite (X : RingedTopos.{v, u, w}) : RingedSite.{u, v, w} :=
  { C := X.C, J := X.J, O := X.O }

end RingedTopos

namespace RingedSite

/-- The ringed topos presented by a ringed site. -/
@[sga "4 IV 11.1.1" "special case"]
abbrev toRingedTopos (X : RingedSite.{u, v, w}) : RingedTopos.{v, u, w} :=
  { C := X.C, J := X.J, O := X.O }

end RingedSite

end AlgebraicGeometry
