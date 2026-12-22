import Foundation
import PDFKit
let u=URL(fileURLWithPath:CommandLine.arguments[1])
guard let d=PDFDocument(url:u) else { fatalError("Not a PDF") }
for i in 0..<d.pageCount { if let p=d.page(at:i),let t=p.string { print("\n=== Page \(i+1) ===\n"+t) } }
