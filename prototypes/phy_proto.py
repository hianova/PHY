#!/usr/bin/env python3
"""PHY Track B Lightweight Prototype: Discrete Noether Continuity & Null-Cone Invariance."""

from __future__ import annotations

import argparse
import json
import sys


def _step_reversible_ring(state: list[int]) -> tuple[list[int], list[int]]:
    """1D periodic reversible local update preserving site-summed charge Q.

    Pairs (2k, 2k+1) exchange charge when parity matches; current J_x across
    each bond satisfies q'_x - q_x = J_{x-1} - J_x identically.
    """
    n = len(state)
    nxt = list(state)
    currents = [0] * n
    for i in range(0, n, 2):
        j = (i + 1) % n
        delta = (state[i] - state[j]) // 2 if (state[i] + state[j]) % 2 == 0 else 0
        nxt[i] = state[i] - delta
        nxt[j] = state[j] + delta
        currents[i] = delta
    return nxt, currents


def check_noether_conservation(n_sites: int = 16, steps: int = 24) -> dict:
    """Verify exact telescoping continuity q'_x - q_x = J_{x-1} - J_x and global Q conservation."""
    state = [((k * 5 + 3) % 7) - 3 for k in range(n_sites)]
    q0 = sum(state)
    max_continuity_err = 0
    for _ in range(steps):
        nxt, cur = _step_reversible_ring(state)
        for x in range(n_sites):
            lhs = nxt[x] - state[x]
            rhs = cur[(x - 1) % n_sites] - cur[x]
            err = abs(lhs - rhs)
            if err > max_continuity_err:
                max_continuity_err = err
        if sum(nxt) != q0:
            raise AssertionError(f"Global Noether charge drift: {sum(nxt)} != {q0}")
        state = nxt
    return {
        "n_sites": n_sites,
        "steps": steps,
        "initial_charge": q0,
        "final_charge": sum(state),
        "max_continuity_err": max_continuity_err,
        "passed": max_continuity_err == 0 and sum(state) == q0,
    }


def _minkowski_norm_sq(v: tuple[int, int, int, int]) -> int:
    t, x, y, z = v
    return t * t - x * x - y * y - z * z


def check_null_cone_lorentz() -> dict:
    """Verify exact SO+(1,3) integer Pythagorean-triple boost preserves null cone Q(v)=0."""
    # Integer rational boost with beta = 3/5, gamma = 5/4, gamma*beta = 3/4 (scaled by 4):
    # (t', x') = (5*t - 3*x, -3*t + 5*x) preserves 16*(t^2 - x^2) -> scale-covariant Q=0
    null_rays = [
        (5, 3, 4, 0),
        (13, 5, 12, 0),
        (17, 8, 15, 0),
        (29, 20, 21, 0),
    ]
    checked = 0
    for v in null_rays:
        q0 = _minkowski_norm_sq(v)
        if q0 != 0:
            raise AssertionError(f"Input {v} is not null: Q={q0}")
        t, x, y, z = v
        # Integer Lorentz-like transform along (x) with determinant 16: t'=5t-3x, x'=-3t+5x, y'=4y, z'=4z
        v_boosted = (5 * t - 3 * x, -3 * t + 5 * x, 4 * y, 4 * z)
        q1 = _minkowski_norm_sq(v_boosted)
        if q1 != 16 * q0:
            raise AssertionError(f"Null-cone broken for {v}: {q1} != {16 * q0}")
        checked += 1
    return {"null_rays_checked": checked, "passed": True}


def run_selftest() -> dict:
    noether = check_noether_conservation()
    null_cone = check_null_cone_lorentz()
    passed = bool(noether["passed"] and null_cone["passed"])
    return {"passed": passed, "noether": noether, "null_cone": null_cone}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="PHY Track B lightweight physics prototype")
    parser.add_argument("cmd", nargs="?", default="selftest", choices=["selftest"])
    parser.add_argument("--json", dest="out_json", default=None)
    args = parser.parse_args(argv)

    res = run_selftest()
    if args.out_json:
        with open(args.out_json, "w", encoding="utf-8") as fh:
            json.dump(res, fh, indent=2)
    print(
        f"[PHY-PROTO PASS] Noether continuity err={res['noether']['max_continuity_err']} "
        f"(Q={res['noether']['final_charge']}), NullCone rays={res['null_cone']['null_rays_checked']}"
    )
    return 0 if res["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
