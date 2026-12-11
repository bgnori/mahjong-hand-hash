#!/usr/bin/env python3

import argparse
import json
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path


HAND_HASH_ROOT = Path(__file__).resolve().parents[1]
WORKSPACE_ROOT = HAND_HASH_ROOT.parent
LOADER_ROOT = WORKSPACE_ROOT / "mahjong-game-recording-db"
PARSER_DIR = WORKSPACE_ROOT / "tools" / "tenhou-streaming-parser"
PARSER = PARSER_DIR / ".lake" / "build" / "bin" / "tenhou-streaming-parser"
BENCHMARK = HAND_HASH_ROOT / ".lake" / "build" / "bin" / "hand-key-encode-benchmark"
LOADER_TOOLS = LOADER_ROOT / "tools" / "tenhou-parser-db-loader"


def key(request):
    standing = tuple(sorted(request["standing_tile37_codes"]))
    fixed = tuple(sorted(
        (
            meld["call_kind"],
            tuple(sorted(meld["tile37_codes"])),
            meld["relative_from"],
            json.dumps(meld["called_tile37_code"], sort_keys=True),
        )
        for meld in request["fixed_melds"]
    ))
    return standing, fixed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("--count", type=int, default=100)
    parser.add_argument("--repeat-matches", type=int, default=100)
    args = parser.parse_args()
    if args.count <= 0:
        parser.error("--count must be positive")
    if args.repeat_matches <= 0:
        parser.error("--repeat-matches must be positive")

    sys.path.insert(0, str(LOADER_TOOLS))
    import load_tenhou as loader
    import benchmark_replay_shanten as replay_benchmark

    requests = []
    seen = set()
    matches = 0
    with zipfile.ZipFile(args.archive) as archive, tempfile.TemporaryDirectory(
        prefix="hand-key-benchmark-"
    ) as directory:
        for index, entry in enumerate(
            loader.select_entries(archive.infolist(), args.repeat_matches),
            1,
        ):
            matches += 1
            path = Path(directory) / f"record-{index}.xml"
            path.write_bytes(archive.read(entry))
            events = loader.parse_record(PARSER, path, index)
            replay_requests, _ = replay_benchmark.replay(events)
            for request in replay_requests:
                snapshot_key = key(request)
                if snapshot_key in seen:
                    continue
                seen.add(snapshot_key)
                requests.append(request)
                if len(requests) == args.count:
                    break
                break
            if len(requests) == args.count:
                break

    if not BENCHMARK.exists():
        raise SystemExit(
            f"benchmark executable not found: {BENCHMARK}\n"
            "run: lake build hand-key-encode-benchmark"
        )

    payload = json.dumps({"snapshots": requests}, separators=(",", ":"))
    result = subprocess.run(
        [str(BENCHMARK)],
        input=payload,
        text=True,
        capture_output=True,
        check=False,
    )
    if result.returncode != 0:
        raise SystemExit(result.stderr)

    print(
        f"extracted_snapshots={len(requests)} "
        f"matches_scanned={matches}"
    )
    print(result.stdout, end="")


if __name__ == "__main__":
    main()
