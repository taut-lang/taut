# Source-built formula template for `Homebrew/homebrew-core` (`Formula/t/taut.rb`).
#
# Builds the frozen Rust Stage-0 bootstrap seed (`taut-lang/taut-stage0`) and installs
# the Pure-Taut `std/` and `packages/` toolchain from `taut-lang/taut`.
#
# Validate locally with:
#   brew style Formula/t/taut.rb
#   HOMEBREW_NO_INSTALL_FROM_API=1 brew install --build-from-source taut
#   brew test taut
#   brew linkage --test taut
#   brew audit --strict --new taut
class Taut < Formula
  desc "Statically verified systems and AI language with zero-GC memory safety"
  homepage "https://taut-lang.github.io/"
  url "https://github.com/taut-lang/taut/archive/refs/tags/v0.6.1.tar.gz"
  sha256 "REPLACE_WITH_SHA256_SOURCE_TARBALL"
  license "MIT"
  head "https://github.com/taut-lang/taut.git", branch: "main"

  resource "taut-stage0" do
    url "https://github.com/taut-lang/taut-stage0/archive/refs/tags/v0.6.1-stage0-frozen.tar.gz"
    sha256 "REPLACE_WITH_SHA256_STAGE0_SOURCE_TARBALL"
  end

  depends_on "rust" => :build
  depends_on "z3"

  uses_from_macos "curl"

  def install
    resource("taut-stage0").stage do
      system "cargo", "install", *std_cargo_args(path: "crates/taut-cli")
    end

    pkgshare.install "std", "packages", "api"
  end

  test do
    assert_match version.to_s, shell_output("#{bin}/taut --version")

    (testpath/"percent.taut").write <<~TAUT
      import std.core

      pub type Percent = Int where 0 <= self && self <= 100

      pub pure fn remaining(used Percent) core.NonNegative[Int] {
        100 - used
      }

      pub fn main() Int {
        print(remaining(42))
        0
      }
    TAUT

    assert_match "PASS", shell_output("#{bin}/taut check #{testpath}/percent.taut")
    assert_match "58", shell_output("#{bin}/taut run #{testpath}/percent.taut")
  end
end
