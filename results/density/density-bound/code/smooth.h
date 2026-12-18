// smooth.h: independent online recognizer for finite smooth words (program B).
// Written from the definition: w is finite smooth iff no triple occurs in
// w, D(w), D(D(w)), ... where D = run lengths with a singleton end run deleted
// (an end run of length two is kept).
//
// Treatment differs from the Stack of passage.cpp (program A) on purpose:
//  * a run is emitted to the next level only when it CLOSES (never on doubling);
//  * the persistent state therefore holds D^k of the prefix minus its trailing
//    double runs; acceptance of the current prefix is decided by feeding the
//    trailing "2"s tentatively into a scratch copy, level by level.
//  * levels are stored as bit-parallel masks (letter / double / started).
#pragma once
#include <cstdint>
#include <cstdlib>

struct Smooth {
  uint32_t let = 0;    // bit k: current run letter at level k (0 = '1', 1 = '2')
  uint32_t dbl = 0;    // bit k: current run at level k has length 2
  uint32_t stt = 0;    // bit k: a run at level k has already closed (current run is not the first)
  uint32_t n = 0;      // number of nonempty levels (levels 0..n-1)

  // Feed letter x (0 = '1', 1 = '2') to level k, propagating closed runs upward.
  // Returns false iff a triple appears at some level.
  inline bool feed(uint32_t k, uint32_t x) {
    for (;;) {
      if (k >= 32) abort();
      uint32_t b = 1u << k;
      if (k == n) { n = k + 1; let = (let & ~b) | (x << k); dbl &= ~b; stt &= ~b; return true; }
      uint32_t c = (let >> k) & 1;
      if (x == c) {
        if (dbl & b) return false;
        dbl |= b;
        return true;
      }
      uint32_t len2 = (dbl >> k) & 1;      // closing run length is 1 + len2
      bool emit = len2 || (stt & b);         // the first run is dropped iff it is a singleton
      let = (let & ~b) | (x << k); dbl &= ~b; stt |= b;
      if (!emit) return true;
      x = len2; k = k + 1;                   // letter '1' -> 0, '2' -> 1
    }
  }
  // Is the current prefix finite smooth? The open run at each level is a
  // right-end run: kept iff it is a double. Feed those tentatively.
  inline bool ok() const {
    Smooth s = *this;
    for (uint32_t k = 0; k < s.n; k++)
      if ((s.dbl >> k) & 1)
        if (!s.feed(k + 1, 1)) return false;
    return true;
  }
  // Append top letter x; returns false (and leaves *this unspecified) if the
  // extended word is not finite smooth.
  inline bool push(uint32_t x) { return feed(0, x) && ok(); }
};
