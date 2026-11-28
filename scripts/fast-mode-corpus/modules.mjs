/** Enumerate the benchmark modules from the checkout, including future additions. */
import {readdirSync} from "node:fs";
import {join, relative, resolve, sep} from "node:path";
import {fileURLToPath} from "node:url";

const root = resolve(fileURLToPath(new URL("../..", import.meta.url)));
const corpus = join(root, "Solidity/Examples/Benchmark");

export function benchmarkModules() {
  function walk(directory) {
    return readdirSync(directory, {withFileTypes: true}).flatMap(entry => {
      const path = join(directory, entry.name);
      if (entry.isDirectory()) return walk(path);
      return entry.isFile() && entry.name.endsWith(".lean") ? [path] : [];
    });
  }
  return walk(corpus).map(path => relative(root, path).slice(0, -5).split(sep).join(".")).sort();
}
